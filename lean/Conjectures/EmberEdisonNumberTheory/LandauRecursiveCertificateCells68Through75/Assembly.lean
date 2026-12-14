import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells68Through75.Cells68To69
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells68Through75.Cells70To71
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells68Through75.Cells72To73
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells68Through75.Cells74To75
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRangeAdd.Partition

/-
SPDX-License-Identifier: Apache-2.0
Summation of the checked per-cell certificate values.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

namespace Landau.Cells68Through75

theorem cells_68_to_69 : Landau.recursiveCertificateDataRange 1200 300 160 68 2 = ⟨1587008456188, 282587607724, 151185671321, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 68 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 68 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 69 1) = _
  rw [Landau.Cell68Replay.cell68_certificateDataRange, Landau.Cell69Replay.cell69_certificateDataRange] <;> rfl

theorem cells_70_to_71 : Landau.recursiveCertificateDataRange 1200 300 160 70 2 = ⟨1590767395623, 289721687843, 153045966821, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 70 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 70 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 71 1) = _
  rw [Landau.Cell70Replay.cell70_certificateDataRange, Landau.Cell71Replay.cell71_certificateDataRange] <;> rfl

theorem cells_72_to_73 : Landau.recursiveCertificateDataRange 1200 300 160 72 2 = ⟨1594482575379, 296819458463, 154922210331, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 72 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 72 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 73 1) = _
  rw [Landau.Cell72Replay.cell72_certificateDataRange, Landau.Cell73Replay.cell73_certificateDataRange] <;> rfl

theorem cells_74_to_75 : Landau.recursiveCertificateDataRange 1200 300 160 74 2 = ⟨1598124743650, 303848009941, 156818264606, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 74 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 74 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 75 1) = _
  rw [Landau.Cell74Replay.cell74_certificateDataRange, Landau.Cell75Replay.cell75_certificateDataRange] <;> rfl

theorem cells_68_to_71 : Landau.recursiveCertificateDataRange 1200 300 160 68 4 = ⟨3177775851811, 572309295567, 304231638142, 4⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 68 2 2).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 68 2)
    (Landau.recursiveCertificateDataRange 1200 300 160 70 2) = _
  rw [cells_68_to_69, cells_70_to_71] <;> rfl

theorem cells_72_to_75 : Landau.recursiveCertificateDataRange 1200 300 160 72 4 = ⟨3192607319029, 600667468404, 311740474937, 4⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 72 2 2).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 72 2)
    (Landau.recursiveCertificateDataRange 1200 300 160 74 2) = _
  rw [cells_72_to_73, cells_74_to_75] <;> rfl

theorem cells_68_to_75 : Landau.recursiveCertificateDataRange 1200 300 160 68 8 = ⟨6370383170840, 1172976763971, 615972113079, 8⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 68 4 4).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 68 4)
    (Landau.recursiveCertificateDataRange 1200 300 160 72 4) = _
  rw [cells_68_to_71, cells_72_to_75] <;> rfl

end Landau.Cells68Through75
