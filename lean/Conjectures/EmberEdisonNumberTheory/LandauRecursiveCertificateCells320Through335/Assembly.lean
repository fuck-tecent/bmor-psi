import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells320Through335.Cells320To321
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells320Through335.Cells322To323
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells320Through335.Cells324To325
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells320Through335.Cells326To327
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells320Through335.Cells328To329
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells320Through335.Cells330To331
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells320Through335.Cells332To333
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells320Through335.Cells334To335
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRangeAdd.Partition

/-
SPDX-License-Identifier: Apache-2.0
Summation of the checked per-cell certificate values.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

namespace Landau.Cells320Through335

theorem cells_320_to_321 : Landau.recursiveCertificateDataRange 1200 300 160 320 2 = ⟨1536675621985, 711283714302, 613930729686, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 320 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 320 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 321 1) = _
  rw [Landau.Cell320Replay.cell320_certificateDataRange, Landau.Cell321Replay.cell321_certificateDataRange] <;> rfl

theorem cells_322_to_323 : Landau.recursiveCertificateDataRange 1200 300 160 322 2 = ⟨1533293542437, 712336128642, 620408946603, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 322 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 322 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 323 1) = _
  rw [Landau.Cell322Replay.cell322_certificateDataRange, Landau.Cell323Replay.cell323_certificateDataRange] <;> rfl

theorem cells_324_to_325 : Landau.recursiveCertificateDataRange 1200 300 160 324 2 = ⟨1530511688918, 714002536723, 626954370338, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 324 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 324 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 325 1) = _
  rw [Landau.Cell324Replay.cell324_certificateDataRange, Landau.Cell325Replay.cell325_certificateDataRange] <;> rfl

theorem cells_326_to_327 : Landau.recursiveCertificateDataRange 1200 300 160 326 2 = ⟨1527165311878, 715033054311, 633653037681, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 326 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 326 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 327 1) = _
  rw [Landau.Cell326Replay.cell326_certificateDataRange, Landau.Cell327Replay.cell327_certificateDataRange] <;> rfl

theorem cells_328_to_329 : Landau.recursiveCertificateDataRange 1200 300 160 328 2 = ⟨1524144987181, 716393881236, 640430237641, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 328 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 328 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 329 1) = _
  rw [Landau.Cell328Replay.cell328_certificateDataRange, Landau.Cell329Replay.cell329_certificateDataRange] <;> rfl

theorem cells_330_to_331 : Landau.recursiveCertificateDataRange 1200 300 160 330 2 = ⟨1520970631845, 717711649671, 647180180521, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 330 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 330 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 331 1) = _
  rw [Landau.Cell330Replay.cell330_certificateDataRange, Landau.Cell331Replay.cell331_certificateDataRange] <;> rfl

theorem cells_332_to_333 : Landau.recursiveCertificateDataRange 1200 300 160 332 2 = ⟨1517796212253, 719049856267, 653994273372, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 332 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 332 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 333 1) = _
  rw [Landau.Cell332Replay.cell332_certificateDataRange, Landau.Cell333Replay.cell333_certificateDataRange] <;> rfl

theorem cells_334_to_335 : Landau.recursiveCertificateDataRange 1200 300 160 334 2 = ⟨1514634631102, 720423554130, 660871315780, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 334 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 334 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 335 1) = _
  rw [Landau.Cell334Replay.cell334_certificateDataRange, Landau.Cell335Replay.cell335_certificateDataRange] <;> rfl

theorem cells_320_to_323 : Landau.recursiveCertificateDataRange 1200 300 160 320 4 = ⟨3069969164422, 1423619842944, 1234339676289, 4⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 320 2 2).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 320 2)
    (Landau.recursiveCertificateDataRange 1200 300 160 322 2) = _
  rw [cells_320_to_321, cells_322_to_323] <;> rfl

theorem cells_324_to_327 : Landau.recursiveCertificateDataRange 1200 300 160 324 4 = ⟨3057677000796, 1429035591034, 1260607408019, 4⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 324 2 2).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 324 2)
    (Landau.recursiveCertificateDataRange 1200 300 160 326 2) = _
  rw [cells_324_to_325, cells_326_to_327] <;> rfl

theorem cells_328_to_331 : Landau.recursiveCertificateDataRange 1200 300 160 328 4 = ⟨3045115619026, 1434105530907, 1287610418162, 4⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 328 2 2).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 328 2)
    (Landau.recursiveCertificateDataRange 1200 300 160 330 2) = _
  rw [cells_328_to_329, cells_330_to_331] <;> rfl

theorem cells_332_to_335 : Landau.recursiveCertificateDataRange 1200 300 160 332 4 = ⟨3032430843355, 1439473410397, 1314865589152, 4⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 332 2 2).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 332 2)
    (Landau.recursiveCertificateDataRange 1200 300 160 334 2) = _
  rw [cells_332_to_333, cells_334_to_335] <;> rfl

theorem cells_320_to_327 : Landau.recursiveCertificateDataRange 1200 300 160 320 8 = ⟨6127646165218, 2852655433978, 2494947084308, 8⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 320 4 4).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 320 4)
    (Landau.recursiveCertificateDataRange 1200 300 160 324 4) = _
  rw [cells_320_to_323, cells_324_to_327] <;> rfl

theorem cells_328_to_335 : Landau.recursiveCertificateDataRange 1200 300 160 328 8 = ⟨6077546462381, 2873578941304, 2602476007314, 8⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 328 4 4).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 328 4)
    (Landau.recursiveCertificateDataRange 1200 300 160 332 4) = _
  rw [cells_328_to_331, cells_332_to_335] <;> rfl

theorem cells_320_to_335 : Landau.recursiveCertificateDataRange 1200 300 160 320 16 = ⟨12205192627599, 5726234375282, 5097423091622, 16⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 320 8 8).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 320 8)
    (Landau.recursiveCertificateDataRange 1200 300 160 328 8) = _
  rw [cells_320_to_327, cells_328_to_335] <;> rfl

end Landau.Cells320Through335
