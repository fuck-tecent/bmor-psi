import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells304Through319.Cells304To305
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells304Through319.Cells306To307
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells304Through319.Cells308To309
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells304Through319.Cells310To311
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells304Through319.Cells312To313
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells304Through319.Cells314To315
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells304Through319.Cells316To317
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells304Through319.Cells318To319
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRangeAdd.Partition

/-
SPDX-License-Identifier: Apache-2.0
Summation of the checked per-cell certificate values.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

namespace Landau.Cells304Through319

theorem cells_304_to_305 : Landau.recursiveCertificateDataRange 1200 300 160 304 2 = ⟨1561173589277, 700888563145, 564332822955, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 304 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 304 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 305 1) = _
  rw [Landau.Cell304Replay.cell304_certificateDataRange, Landau.Cell305Replay.cell305_certificateDataRange] <;> rfl

theorem cells_306_to_307 : Landau.recursiveCertificateDataRange 1200 300 160 306 2 = ⟨1558169190924, 702194553070, 570318444513, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 306 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 306 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 307 1) = _
  rw [Landau.Cell306Replay.cell306_certificateDataRange, Landau.Cell307Replay.cell307_certificateDataRange] <;> rfl

theorem cells_308_to_309 : Landau.recursiveCertificateDataRange 1200 300 160 308 2 = ⟨1554934601390, 703284244101, 576364340133, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 308 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 308 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 309 1) = _
  rw [Landau.Cell308Replay.cell308_certificateDataRange, Landau.Cell309Replay.cell309_certificateDataRange] <;> rfl

theorem cells_310_to_311 : Landau.recursiveCertificateDataRange 1200 300 160 310 2 = ⟨1552131669195, 704818710518, 582472097696, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 310 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 310 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 311 1) = _
  rw [Landau.Cell310Replay.cell310_certificateDataRange, Landau.Cell311Replay.cell311_certificateDataRange] <;> rfl

theorem cells_312_to_313 : Landau.recursiveCertificateDataRange 1200 300 160 312 2 = ⟨1548782164176, 705823930810, 588638331808, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 312 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 312 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 313 1) = _
  rw [Landau.Cell312Replay.cell312_certificateDataRange, Landau.Cell313Replay.cell313_certificateDataRange] <;> rfl

theorem cells_314_to_315 : Landau.recursiveCertificateDataRange 1200 300 160 314 2 = ⟨1545884395499, 707290328971, 594871762408, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 314 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 314 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 315 1) = _
  rw [Landau.Cell314Replay.cell314_certificateDataRange, Landau.Cell315Replay.cell315_certificateDataRange] <;> rfl

theorem cells_316_to_317 : Landau.recursiveCertificateDataRange 1200 300 160 316 2 = ⟨1542743095615, 708541683662, 601154188426, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 316 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 316 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 317 1) = _
  rw [Landau.Cell316Replay.cell316_certificateDataRange, Landau.Cell317Replay.cell317_certificateDataRange] <;> rfl

theorem cells_318_to_319 : Landau.recursiveCertificateDataRange 1200 300 160 318 2 = ⟨1539734506254, 709933227822, 607507474387, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 318 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 318 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 319 1) = _
  rw [Landau.Cell318Replay.cell318_certificateDataRange, Landau.Cell319Replay.cell319_certificateDataRange] <;> rfl

theorem cells_304_to_307 : Landau.recursiveCertificateDataRange 1200 300 160 304 4 = ⟨3119342780201, 1403083116215, 1134651267468, 4⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 304 2 2).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 304 2)
    (Landau.recursiveCertificateDataRange 1200 300 160 306 2) = _
  rw [cells_304_to_305, cells_306_to_307] <;> rfl

theorem cells_308_to_311 : Landau.recursiveCertificateDataRange 1200 300 160 308 4 = ⟨3107066270585, 1408102954619, 1158836437829, 4⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 308 2 2).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 308 2)
    (Landau.recursiveCertificateDataRange 1200 300 160 310 2) = _
  rw [cells_308_to_309, cells_310_to_311] <;> rfl

theorem cells_312_to_315 : Landau.recursiveCertificateDataRange 1200 300 160 312 4 = ⟨3094666559675, 1413114259781, 1183510094216, 4⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 312 2 2).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 312 2)
    (Landau.recursiveCertificateDataRange 1200 300 160 314 2) = _
  rw [cells_312_to_313, cells_314_to_315] <;> rfl

theorem cells_316_to_319 : Landau.recursiveCertificateDataRange 1200 300 160 316 4 = ⟨3082477601869, 1418474911484, 1208661662813, 4⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 316 2 2).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 316 2)
    (Landau.recursiveCertificateDataRange 1200 300 160 318 2) = _
  rw [cells_316_to_317, cells_318_to_319] <;> rfl

theorem cells_304_to_311 : Landau.recursiveCertificateDataRange 1200 300 160 304 8 = ⟨6226409050786, 2811186070834, 2293487705297, 8⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 304 4 4).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 304 4)
    (Landau.recursiveCertificateDataRange 1200 300 160 308 4) = _
  rw [cells_304_to_307, cells_308_to_311] <;> rfl

theorem cells_312_to_319 : Landau.recursiveCertificateDataRange 1200 300 160 312 8 = ⟨6177144161544, 2831589171265, 2392171757029, 8⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 312 4 4).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 312 4)
    (Landau.recursiveCertificateDataRange 1200 300 160 316 4) = _
  rw [cells_312_to_315, cells_316_to_319] <;> rfl

theorem cells_304_to_319 : Landau.recursiveCertificateDataRange 1200 300 160 304 16 = ⟨12403553212330, 5642775242099, 4685659462326, 16⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 304 8 8).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 304 8)
    (Landau.recursiveCertificateDataRange 1200 300 160 312 8) = _
  rw [cells_304_to_311, cells_312_to_319] <;> rfl

end Landau.Cells304Through319
