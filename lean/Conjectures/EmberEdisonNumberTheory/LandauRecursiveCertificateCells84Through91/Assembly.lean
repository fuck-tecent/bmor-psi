import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells84Through91.Cells84To85
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells84Through91.Cells86To87
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells84Through91.Cells88To89
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells84Through91.Cells90To91
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRangeAdd.Partition

/-
SPDX-License-Identifier: Apache-2.0
Summation of the checked per-cell certificate values.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

namespace Landau.Cells84Through91

theorem cells_84_to_85 : Landau.recursiveCertificateDataRange 1200 300 160 84 2 = ⟨1615294477625, 338042756058, 166566827782, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 84 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 84 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 85 1) = _
  rw [Landau.Cell84Replay.cell84_certificateDataRange, Landau.Cell85Replay.cell85_certificateDataRange] <;> rfl

theorem cells_86_to_87 : Landau.recursiveCertificateDataRange 1200 300 160 86 2 = ⟨1618510247325, 344677237459, 168576608645, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 86 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 86 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 87 1) = _
  rw [Landau.Cell86Replay.cell86_certificateDataRange, Landau.Cell87Replay.cell87_certificateDataRange] <;> rfl

theorem cells_88_to_89 : Landau.recursiveCertificateDataRange 1200 300 160 88 2 = ⟨1621633187105, 351226453082, 170603928567, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 88 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 88 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 89 1) = _
  rw [Landau.Cell88Replay.cell88_certificateDataRange, Landau.Cell89Replay.cell89_certificateDataRange] <;> rfl

theorem cells_90_to_91 : Landau.recursiveCertificateDataRange 1200 300 160 90 2 = ⟨1624671068404, 357696910212, 172650275662, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 90 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 90 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 91 1) = _
  rw [Landau.Cell90Replay.cell90_certificateDataRange, Landau.Cell91Replay.cell91_certificateDataRange] <;> rfl

theorem cells_84_to_87 : Landau.recursiveCertificateDataRange 1200 300 160 84 4 = ⟨3233804724950, 682719993517, 335143436427, 4⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 84 2 2).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 84 2)
    (Landau.recursiveCertificateDataRange 1200 300 160 86 2) = _
  rw [cells_84_to_85, cells_86_to_87] <;> rfl

theorem cells_88_to_91 : Landau.recursiveCertificateDataRange 1200 300 160 88 4 = ⟨3246304255509, 708923363294, 343254204229, 4⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 88 2 2).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 88 2)
    (Landau.recursiveCertificateDataRange 1200 300 160 90 2) = _
  rw [cells_88_to_89, cells_90_to_91] <;> rfl

theorem cells_84_to_91 : Landau.recursiveCertificateDataRange 1200 300 160 84 8 = ⟨6480108980459, 1391643356811, 678397640656, 8⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 84 4 4).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 84 4)
    (Landau.recursiveCertificateDataRange 1200 300 160 88 4) = _
  rw [cells_84_to_87, cells_88_to_91] <;> rfl

end Landau.Cells84Through91
