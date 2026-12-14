import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells8Through11.Cells10To11
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells8Through11.Cells8To9
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRangeAdd.Partition

/-
SPDX-License-Identifier: Apache-2.0
Summation of the checked per-cell certificate values.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

namespace Landau.Cells8Through11

theorem cells_8_to_9 : Landau.recursiveCertificateDataRange 1200 300 160 8 2 = ⟨1442268449670, 38981886399, 102933783889, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 8 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 8 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 9 1) = _
  rw [Landau.Cell8Replay.cell8_certificateDataRange, Landau.Cell9Replay.cell9_certificateDataRange] <;> rfl

theorem cells_10_to_11 : Landau.recursiveCertificateDataRange 1200 300 160 10 2 = ⟨1448065367027, 48001493454, 104330080027, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 10 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 10 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 11 1) = _
  rw [Landau.Cell10Replay.cell10_certificateDataRange, Landau.Cell11Replay.cell11_certificateDataRange] <;> rfl

theorem cells_8_to_11 : Landau.recursiveCertificateDataRange 1200 300 160 8 4 = ⟨2890333816697, 86983379853, 207263863916, 4⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 8 2 2).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 8 2)
    (Landau.recursiveCertificateDataRange 1200 300 160 10 2) = _
  rw [cells_8_to_9, cells_10_to_11] <;> rfl

end Landau.Cells8Through11
