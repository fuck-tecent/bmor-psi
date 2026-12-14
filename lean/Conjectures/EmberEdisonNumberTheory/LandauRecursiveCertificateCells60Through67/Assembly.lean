import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells60Through67.Cells60To61
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells60Through67.Cells62To63
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells60Through67.Cells64To65
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells60Through67.Cells66To67
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRangeAdd.Partition

/-
SPDX-License-Identifier: Apache-2.0
Summation of the checked per-cell certificate values.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

namespace Landau.Cells60Through67

theorem cells_60_to_61 : Landau.recursiveCertificateDataRange 1200 300 160 60 2 = ⟨1571230233725, 253355311601, 143927949690, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 60 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 60 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 61 1) = _
  rw [Landau.Cell60Replay.cell60_certificateDataRange, Landau.Cell61Replay.cell61_certificateDataRange] <;> rfl

theorem cells_62_to_63 : Landau.recursiveCertificateDataRange 1200 300 160 62 2 = ⟨1575290061698, 260769886645, 145717056476, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 62 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 62 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 63 1) = _
  rw [Landau.Cell62Replay.cell62_certificateDataRange, Landau.Cell63Replay.cell63_certificateDataRange] <;> rfl

theorem cells_64_to_65 : Landau.recursiveCertificateDataRange 1200 300 160 64 2 = ⟨1579274954092, 268116869204, 147521418715, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 64 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 64 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 65 1) = _
  rw [Landau.Cell64Replay.cell64_certificateDataRange, Landau.Cell65Replay.cell65_certificateDataRange] <;> rfl

theorem cells_66_to_67 : Landau.recursiveCertificateDataRange 1200 300 160 66 2 = ⟨1583162473216, 275368354903, 149346699625, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 66 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 66 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 67 1) = _
  rw [Landau.Cell66Replay.cell66_certificateDataRange, Landau.Cell67Replay.cell67_certificateDataRange] <;> rfl

theorem cells_60_to_63 : Landau.recursiveCertificateDataRange 1200 300 160 60 4 = ⟨3146520295423, 514125198246, 289645006166, 4⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 60 2 2).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 60 2)
    (Landau.recursiveCertificateDataRange 1200 300 160 62 2) = _
  rw [cells_60_to_61, cells_62_to_63] <;> rfl

theorem cells_64_to_67 : Landau.recursiveCertificateDataRange 1200 300 160 64 4 = ⟨3162437427308, 543485224107, 296868118340, 4⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 64 2 2).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 64 2)
    (Landau.recursiveCertificateDataRange 1200 300 160 66 2) = _
  rw [cells_64_to_65, cells_66_to_67] <;> rfl

theorem cells_60_to_67 : Landau.recursiveCertificateDataRange 1200 300 160 60 8 = ⟨6308957722731, 1057610422353, 586513124506, 8⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 60 4 4).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 60 4)
    (Landau.recursiveCertificateDataRange 1200 300 160 64 4) = _
  rw [cells_60_to_63, cells_64_to_67] <;> rfl

end Landau.Cells60Through67
