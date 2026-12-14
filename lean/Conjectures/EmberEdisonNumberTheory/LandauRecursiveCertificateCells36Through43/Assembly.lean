import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells36Through43.Cells36To37
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells36Through43.Cells38To39
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells36Through43.Cells40To41
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells36Through43.Cells42To43
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRangeAdd.Partition

/-
SPDX-License-Identifier: Apache-2.0
Summation of the checked per-cell certificate values.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

namespace Landau.Cells36Through43

theorem cells_36_to_37 : Landau.recursiveCertificateDataRange 1200 300 160 36 2 = ⟨1517374609309, 159647347641, 123747904142, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 36 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 36 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 37 1) = _
  rw [Landau.Cell36Replay.cell36_certificateDataRange, Landau.Cell37Replay.cell37_certificateDataRange] <;> rfl

theorem cells_38_to_39 : Landau.recursiveCertificateDataRange 1200 300 160 38 2 = ⟨1522232137313, 167798041423, 125342017618, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 38 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 38 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 39 1) = _
  rw [Landau.Cell38Replay.cell38_certificateDataRange, Landau.Cell39Replay.cell39_certificateDataRange] <;> rfl

theorem cells_40_to_41 : Landau.recursiveCertificateDataRange 1200 300 160 40 2 = ⟨1527037848880, 175900479031, 126952964613, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 40 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 40 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 41 1) = _
  rw [Landau.Cell40Replay.cell40_certificateDataRange, Landau.Cell41Replay.cell41_certificateDataRange] <;> rfl

theorem cells_42_to_43 : Landau.recursiveCertificateDataRange 1200 300 160 42 2 = ⟨1531756969035, 183921725179, 128579078908, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 42 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 42 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 43 1) = _
  rw [Landau.Cell42Replay.cell42_certificateDataRange, Landau.Cell43Replay.cell43_certificateDataRange] <;> rfl

theorem cells_36_to_39 : Landau.recursiveCertificateDataRange 1200 300 160 36 4 = ⟨3039606746622, 327445389064, 249089921760, 4⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 36 2 2).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 36 2)
    (Landau.recursiveCertificateDataRange 1200 300 160 38 2) = _
  rw [cells_36_to_37, cells_38_to_39] <;> rfl

theorem cells_40_to_43 : Landau.recursiveCertificateDataRange 1200 300 160 40 4 = ⟨3058794817915, 359822204210, 255532043521, 4⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 40 2 2).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 40 2)
    (Landau.recursiveCertificateDataRange 1200 300 160 42 2) = _
  rw [cells_40_to_41, cells_42_to_43] <;> rfl

theorem cells_36_to_43 : Landau.recursiveCertificateDataRange 1200 300 160 36 8 = ⟨6098401564537, 687267593274, 504621965281, 8⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 36 4 4).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 36 4)
    (Landau.recursiveCertificateDataRange 1200 300 160 40 4) = _
  rw [cells_36_to_39, cells_40_to_43] <;> rfl

end Landau.Cells36Through43
