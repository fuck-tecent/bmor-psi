import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells52Through59.Cells52To53
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells52Through59.Cells54To55
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells52Through59.Cells56To57
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells52Through59.Cells58To59
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRangeAdd.Partition

/-
SPDX-License-Identifier: Apache-2.0
Summation of the checked per-cell certificate values.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

namespace Landau.Cells52Through59

theorem cells_52_to_53 : Landau.recursiveCertificateDataRange 1200 300 160 52 2 = ⟨1554382714447, 223138573416, 136943877138, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 52 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 52 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 53 1) = _
  rw [Landau.Cell52Replay.cell52_certificateDataRange, Landau.Cell53Replay.cell53_certificateDataRange] <;> rfl

theorem cells_54_to_55 : Landau.recursiveCertificateDataRange 1200 300 160 54 2 = ⟨1558691783731, 230782203020, 138664702286, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 54 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 54 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 55 1) = _
  rw [Landau.Cell54Replay.cell54_certificateDataRange, Landau.Cell55Replay.cell55_certificateDataRange] <;> rfl

theorem cells_56_to_57 : Landau.recursiveCertificateDataRange 1200 300 160 56 2 = ⟨1562942416022, 238372799993, 140401955168, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 56 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 56 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 57 1) = _
  rw [Landau.Cell56Replay.cell56_certificateDataRange, Landau.Cell57Replay.cell57_certificateDataRange] <;> rfl

theorem cells_58_to_59 : Landau.recursiveCertificateDataRange 1200 300 160 58 2 = ⟨1567113784794, 245887884558, 142157477960, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 58 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 58 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 59 1) = _
  rw [Landau.Cell58Replay.cell58_certificateDataRange, Landau.Cell59Replay.cell59_certificateDataRange] <;> rfl

theorem cells_52_to_55 : Landau.recursiveCertificateDataRange 1200 300 160 52 4 = ⟨3113074498178, 453920776436, 275608579424, 4⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 52 2 2).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 52 2)
    (Landau.recursiveCertificateDataRange 1200 300 160 54 2) = _
  rw [cells_52_to_53, cells_54_to_55] <;> rfl

theorem cells_56_to_59 : Landau.recursiveCertificateDataRange 1200 300 160 56 4 = ⟨3130056200816, 484260684551, 282559433128, 4⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 56 2 2).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 56 2)
    (Landau.recursiveCertificateDataRange 1200 300 160 58 2) = _
  rw [cells_56_to_57, cells_58_to_59] <;> rfl

theorem cells_52_to_59 : Landau.recursiveCertificateDataRange 1200 300 160 52 8 = ⟨6243130698994, 938181460987, 558168012552, 8⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 52 4 4).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 52 4)
    (Landau.recursiveCertificateDataRange 1200 300 160 56 4) = _
  rw [cells_52_to_55, cells_56_to_59] <;> rfl

end Landau.Cells52Through59
