import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells272Through287.Cells272To273
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells272Through287.Cells274To275
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells272Through287.Cells276To277
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells272Through287.Cells278To279
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells272Through287.Cells280To281
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells272Through287.Cells282To283
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells272Through287.Cells284To285
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells272Through287.Cells286To287
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRangeAdd.Partition

/-
SPDX-License-Identifier: Apache-2.0
Summation of the checked per-cell certificate values.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

namespace Landau.Cells272Through287

theorem cells_272_to_273 : Landau.recursiveCertificateDataRange 1200 300 160 272 2 = ⟨1607686190088, 680296621745, 476162649376, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 272 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 272 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 273 1) = _
  rw [Landau.Cell272Replay.cell272_certificateDataRange, Landau.Cell273Replay.cell273_certificateDataRange] <;> rfl

theorem cells_274_to_275 : Landau.recursiveCertificateDataRange 1200 300 160 274 2 = ⟨1604792960520, 681534209880, 481243779641, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 274 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 274 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 275 1) = _
  rw [Landau.Cell274Replay.cell274_certificateDataRange, Landau.Cell275Replay.cell275_certificateDataRange] <;> rfl

theorem cells_276_to_277 : Landau.recursiveCertificateDataRange 1200 300 160 276 2 = ⟨1602119312831, 682981754597, 486396999859, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 276 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 276 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 277 1) = _
  rw [Landau.Cell276Replay.cell276_certificateDataRange, Landau.Cell277Replay.cell277_certificateDataRange] <;> rfl

theorem cells_278_to_279 : Landau.recursiveCertificateDataRange 1200 300 160 278 2 = ⟨1598995623264, 683990469450, 491602136796, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 278 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 278 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 279 1) = _
  rw [Landau.Cell278Replay.cell278_certificateDataRange, Landau.Cell279Replay.cell279_certificateDataRange] <;> rfl

theorem cells_280_to_281 : Landau.recursiveCertificateDataRange 1200 300 160 280 2 = ⟨1596336269341, 685468991861, 496865603324, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 280 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 280 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 281 1) = _
  rw [Landau.Cell280Replay.cell280_certificateDataRange, Landau.Cell281Replay.cell281_certificateDataRange] <;> rfl

theorem cells_282_to_283 : Landau.recursiveCertificateDataRange 1200 300 160 282 2 = ⟨1593425446814, 686714157398, 502175441465, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 282 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 282 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 283 1) = _
  rw [Landau.Cell282Replay.cell282_certificateDataRange, Landau.Cell283Replay.cell283_certificateDataRange] <;> rfl

theorem cells_284_to_285 : Landau.recursiveCertificateDataRange 1200 300 160 284 2 = ⟨1590401194568, 687857683483, 507538661925, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 284 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 284 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 285 1) = _
  rw [Landau.Cell284Replay.cell284_certificateDataRange, Landau.Cell285Replay.cell285_certificateDataRange] <;> rfl

theorem cells_286_to_287 : Landau.recursiveCertificateDataRange 1200 300 160 286 2 = ⟨1587698336810, 689336968440, 512953389547, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 286 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 286 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 287 1) = _
  rw [Landau.Cell286Replay.cell286_certificateDataRange, Landau.Cell287Replay.cell287_certificateDataRange] <;> rfl

theorem cells_272_to_275 : Landau.recursiveCertificateDataRange 1200 300 160 272 4 = ⟨3212479150608, 1361830831625, 957406429017, 4⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 272 2 2).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 272 2)
    (Landau.recursiveCertificateDataRange 1200 300 160 274 2) = _
  rw [cells_272_to_273, cells_274_to_275] <;> rfl

theorem cells_276_to_279 : Landau.recursiveCertificateDataRange 1200 300 160 276 4 = ⟨3201114936095, 1366972224047, 977999136655, 4⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 276 2 2).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 276 2)
    (Landau.recursiveCertificateDataRange 1200 300 160 278 2) = _
  rw [cells_276_to_277, cells_278_to_279] <;> rfl

theorem cells_280_to_283 : Landau.recursiveCertificateDataRange 1200 300 160 280 4 = ⟨3189761716155, 1372183149259, 999041044789, 4⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 280 2 2).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 280 2)
    (Landau.recursiveCertificateDataRange 1200 300 160 282 2) = _
  rw [cells_280_to_281, cells_282_to_283] <;> rfl

theorem cells_284_to_287 : Landau.recursiveCertificateDataRange 1200 300 160 284 4 = ⟨3178099531378, 1377194651923, 1020492051472, 4⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 284 2 2).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 284 2)
    (Landau.recursiveCertificateDataRange 1200 300 160 286 2) = _
  rw [cells_284_to_285, cells_286_to_287] <;> rfl

theorem cells_272_to_279 : Landau.recursiveCertificateDataRange 1200 300 160 272 8 = ⟨6413594086703, 2728803055672, 1935405565672, 8⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 272 4 4).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 272 4)
    (Landau.recursiveCertificateDataRange 1200 300 160 276 4) = _
  rw [cells_272_to_275, cells_276_to_279] <;> rfl

theorem cells_280_to_287 : Landau.recursiveCertificateDataRange 1200 300 160 280 8 = ⟨6367861247533, 2749377801182, 2019533096261, 8⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 280 4 4).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 280 4)
    (Landau.recursiveCertificateDataRange 1200 300 160 284 4) = _
  rw [cells_280_to_283, cells_284_to_287] <;> rfl

theorem cells_272_to_287 : Landau.recursiveCertificateDataRange 1200 300 160 272 16 = ⟨12781455334236, 5478180856854, 3954938661933, 16⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 272 8 8).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 272 8)
    (Landau.recursiveCertificateDataRange 1200 300 160 280 8) = _
  rw [cells_272_to_279, cells_280_to_287] <;> rfl

end Landau.Cells272Through287
