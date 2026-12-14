import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells76Through83.Cells76To77
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells76Through83.Cells78To79
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells76Through83.Cells80To81
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells76Through83.Cells82To83
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRangeAdd.Partition

/-
SPDX-License-Identifier: Apache-2.0
Summation of the checked per-cell certificate values.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

namespace Landau.Cells76Through83

theorem cells_76_to_77 : Landau.recursiveCertificateDataRange 1200 300 160 76 2 = ⟨1601686531642, 310803713169, 158730597480, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 76 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 76 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 77 1) = _
  rw [Landau.Cell76Replay.cell76_certificateDataRange, Landau.Cell77Replay.cell77_certificateDataRange] <;> rfl

theorem cells_78_to_79 : Landau.recursiveCertificateDataRange 1200 300 160 78 2 = ⟨1605174827954, 317691736406, 160661139192, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 78 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 78 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 79 1) = _
  rw [Landau.Cell78Replay.cell78_certificateDataRange, Landau.Cell79Replay.cell79_certificateDataRange] <;> rfl

theorem cells_80_to_81 : Landau.recursiveCertificateDataRange 1200 300 160 80 2 = ⟨1608588118795, 324510368983, 162610298190, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 80 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 80 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 81 1) = _
  rw [Landau.Cell80Replay.cell80_certificateDataRange, Landau.Cell81Replay.cell81_certificateDataRange] <;> rfl

theorem cells_82_to_83 : Landau.recursiveCertificateDataRange 1200 300 160 82 2 = ⟨1611967499669, 331298923020, 164580072420, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 82 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 82 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 83 1) = _
  rw [Landau.Cell82Replay.cell82_certificateDataRange, Landau.Cell83Replay.cell83_certificateDataRange] <;> rfl

theorem cells_76_to_79 : Landau.recursiveCertificateDataRange 1200 300 160 76 4 = ⟨3206861359596, 628495449575, 319391736672, 4⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 76 2 2).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 76 2)
    (Landau.recursiveCertificateDataRange 1200 300 160 78 2) = _
  rw [cells_76_to_77, cells_78_to_79] <;> rfl

theorem cells_80_to_83 : Landau.recursiveCertificateDataRange 1200 300 160 80 4 = ⟨3220555618464, 655809292003, 327190370610, 4⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 80 2 2).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 80 2)
    (Landau.recursiveCertificateDataRange 1200 300 160 82 2) = _
  rw [cells_80_to_81, cells_82_to_83] <;> rfl

theorem cells_76_to_83 : Landau.recursiveCertificateDataRange 1200 300 160 76 8 = ⟨6427416978060, 1284304741578, 646582107282, 8⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 76 4 4).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 76 4)
    (Landau.recursiveCertificateDataRange 1200 300 160 80 4) = _
  rw [cells_76_to_79, cells_80_to_83] <;> rfl

end Landau.Cells76Through83
