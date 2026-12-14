import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells132Through139.Cells132To133
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells132Through139.Cells134To135
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells132Through139.Cells136To137
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells132Through139.Cells138To139
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRangeAdd.Partition

/-
SPDX-License-Identifier: Apache-2.0
Summation of the checked per-cell certificate values.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

namespace Landau.Cells132Through139

theorem cells_132_to_133 : Landau.recursiveCertificateDataRange 1200 300 160 132 2 = ⟨1673281859537, 479725069702, 220564168787, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 132 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 132 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 133 1) = _
  rw [Landau.Cell132Replay.cell132_certificateDataRange, Landau.Cell133Replay.cell133_certificateDataRange] <;> rfl

theorem cells_134_to_135 : Landau.recursiveCertificateDataRange 1200 300 160 134 2 = ⟨1674807699722, 484813347699, 223099702652, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 134 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 134 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 135 1) = _
  rw [Landau.Cell134Replay.cell134_certificateDataRange, Landau.Cell135Replay.cell135_certificateDataRange] <;> rfl

theorem cells_136_to_137 : Landau.recursiveCertificateDataRange 1200 300 160 136 2 = ⟨1676286800969, 489859794936, 225661536772, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 136 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 136 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 137 1) = _
  rw [Landau.Cell136Replay.cell136_certificateDataRange, Landau.Cell137Replay.cell137_certificateDataRange] <;> rfl

theorem cells_138_to_139 : Landau.recursiveCertificateDataRange 1200 300 160 138 2 = ⟨1677669581318, 494815720197, 228249071812, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 138 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 138 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 139 1) = _
  rw [Landau.Cell138Replay.cell138_certificateDataRange, Landau.Cell139Replay.cell139_certificateDataRange] <;> rfl

theorem cells_132_to_135 : Landau.recursiveCertificateDataRange 1200 300 160 132 4 = ⟨3348089559259, 964538417401, 443663871439, 4⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 132 2 2).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 132 2)
    (Landau.recursiveCertificateDataRange 1200 300 160 134 2) = _
  rw [cells_132_to_133, cells_134_to_135] <;> rfl

theorem cells_136_to_139 : Landau.recursiveCertificateDataRange 1200 300 160 136 4 = ⟨3353956382287, 984675515133, 453910608584, 4⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 136 2 2).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 136 2)
    (Landau.recursiveCertificateDataRange 1200 300 160 138 2) = _
  rw [cells_136_to_137, cells_138_to_139] <;> rfl

theorem cells_132_to_139 : Landau.recursiveCertificateDataRange 1200 300 160 132 8 = ⟨6702045941546, 1949213932534, 897574480023, 8⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 132 4 4).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 132 4)
    (Landau.recursiveCertificateDataRange 1200 300 160 136 4) = _
  rw [cells_132_to_135, cells_136_to_139] <;> rfl

end Landau.Cells132Through139
