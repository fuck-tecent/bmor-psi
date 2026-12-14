import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells288Through303.Cells288To289
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells288Through303.Cells290To291
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells288Through303.Cells292To293
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells288Through303.Cells294To295
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells288Through303.Cells296To297
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells288Through303.Cells298To299
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells288Through303.Cells300To301
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells288Through303.Cells302To303
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRangeAdd.Partition

/-
SPDX-License-Identifier: Apache-2.0
Summation of the checked per-cell certificate values.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

namespace Landau.Cells288Through303

theorem cells_288_to_289 : Landau.recursiveCertificateDataRange 1200 300 160 288 2 = ⟨1584638814051, 690464461254, 518429822961, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 288 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 288 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 289 1) = _
  rw [Landau.Cell288Replay.cell288_certificateDataRange, Landau.Cell289Replay.cell289_certificateDataRange] <;> rfl

theorem cells_290_to_291 : Landau.recursiveCertificateDataRange 1200 300 160 290 2 = ⟨1581803763603, 691832896862, 523957080994, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 290 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 290 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 291 1) = _
  rw [Landau.Cell290Replay.cell290_certificateDataRange, Landau.Cell291Replay.cell291_certificateDataRange] <;> rfl

theorem cells_292_to_293 : Landau.recursiveCertificateDataRange 1200 300 160 292 2 = ⟨1578864170231, 693112011714, 529537137500, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 292 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 292 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 293 1) = _
  rw [Landau.Cell292Replay.cell292_certificateDataRange, Landau.Cell293Replay.cell293_certificateDataRange] <;> rfl

theorem cells_294_to_295 : Landau.recursiveCertificateDataRange 1200 300 160 294 2 = ⟨1575855947341, 694332944221, 535175501875, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 294 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 294 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 295 1) = _
  rw [Landau.Cell294Replay.cell294_certificateDataRange, Landau.Cell295Replay.cell295_certificateDataRange] <;> rfl

theorem cells_296_to_297 : Landau.recursiveCertificateDataRange 1200 300 160 296 2 = ⟨1573094931816, 695818448381, 540866001116, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 296 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 296 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 297 1) = _
  rw [Landau.Cell296Replay.cell296_certificateDataRange, Landau.Cell297Replay.cell297_certificateDataRange] <;> rfl

theorem cells_298_to_299 : Landau.recursiveCertificateDataRange 1200 300 160 298 2 = ⟨1569870662018, 696847484775, 546619966175, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 298 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 298 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 299 1) = _
  rw [Landau.Cell298Replay.cell298_certificateDataRange, Landau.Cell299Replay.cell299_certificateDataRange] <;> rfl

theorem cells_300_to_301 : Landau.recursiveCertificateDataRange 1200 300 160 300 2 = ⟨1567024828249, 698275315898, 552424588067, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 300 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 300 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 301 1) = _
  rw [Landau.Cell300Replay.cell300_certificateDataRange, Landau.Cell301Replay.cell301_certificateDataRange] <;> rfl

theorem cells_302_to_303 : Landau.recursiveCertificateDataRange 1200 300 160 302 2 = ⟨1563951619901, 699372620574, 558404150180, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 302 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 302 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 303 1) = _
  rw [Landau.Cell302Replay.cell302_certificateDataRange, Landau.Cell303Replay.cell303_certificateDataRange] <;> rfl

theorem cells_288_to_291 : Landau.recursiveCertificateDataRange 1200 300 160 288 4 = ⟨3166442577654, 1382297358116, 1042386903955, 4⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 288 2 2).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 288 2)
    (Landau.recursiveCertificateDataRange 1200 300 160 290 2) = _
  rw [cells_288_to_289, cells_290_to_291] <;> rfl

theorem cells_292_to_295 : Landau.recursiveCertificateDataRange 1200 300 160 292 4 = ⟨3154720117572, 1387444955935, 1064712639375, 4⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 292 2 2).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 292 2)
    (Landau.recursiveCertificateDataRange 1200 300 160 294 2) = _
  rw [cells_292_to_293, cells_294_to_295] <;> rfl

theorem cells_296_to_299 : Landau.recursiveCertificateDataRange 1200 300 160 296 4 = ⟨3142965593834, 1392665933156, 1087485967291, 4⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 296 2 2).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 296 2)
    (Landau.recursiveCertificateDataRange 1200 300 160 298 2) = _
  rw [cells_296_to_297, cells_298_to_299] <;> rfl

theorem cells_300_to_303 : Landau.recursiveCertificateDataRange 1200 300 160 300 4 = ⟨3130976448150, 1397647936472, 1110828738247, 4⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 300 2 2).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 300 2)
    (Landau.recursiveCertificateDataRange 1200 300 160 302 2) = _
  rw [cells_300_to_301, cells_302_to_303] <;> rfl

theorem cells_288_to_295 : Landau.recursiveCertificateDataRange 1200 300 160 288 8 = ⟨6321162695226, 2769742314051, 2107099543330, 8⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 288 4 4).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 288 4)
    (Landau.recursiveCertificateDataRange 1200 300 160 292 4) = _
  rw [cells_288_to_291, cells_292_to_295] <;> rfl

theorem cells_296_to_303 : Landau.recursiveCertificateDataRange 1200 300 160 296 8 = ⟨6273942041984, 2790313869628, 2198314705538, 8⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 296 4 4).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 296 4)
    (Landau.recursiveCertificateDataRange 1200 300 160 300 4) = _
  rw [cells_296_to_299, cells_300_to_303] <;> rfl

theorem cells_288_to_303 : Landau.recursiveCertificateDataRange 1200 300 160 288 16 = ⟨12595104737210, 5560056183679, 4305414248868, 16⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 288 8 8).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 288 8)
    (Landau.recursiveCertificateDataRange 1200 300 160 296 8) = _
  rw [cells_288_to_295, cells_296_to_303] <;> rfl

end Landau.Cells288Through303
