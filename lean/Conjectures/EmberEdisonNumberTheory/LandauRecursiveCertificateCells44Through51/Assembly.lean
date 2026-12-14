import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells44Through51.Cells44To45
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells44Through51.Cells46To47
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells44Through51.Cells48To49
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells44Through51.Cells50To51
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRangeAdd.Partition

/-
SPDX-License-Identifier: Apache-2.0
Summation of the checked per-cell certificate values.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

namespace Landau.Cells44Through51

theorem cells_44_to_45 : Landau.recursiveCertificateDataRange 1200 300 160 44 2 = ⟨1536417266705, 191889422581, 130220661558, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 44 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 44 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 45 1) = _
  rw [Landau.Cell44Replay.cell44_certificateDataRange, Landau.Cell45Replay.cell45_certificateDataRange] <;> rfl

theorem cells_46_to_47 : Landau.recursiveCertificateDataRange 1200 300 160 46 2 = ⟨1541007190115, 199793947330, 131875961738, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 46 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 46 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 47 1) = _
  rw [Landau.Cell46Replay.cell46_certificateDataRange, Landau.Cell47Replay.cell47_certificateDataRange] <;> rfl

theorem cells_48_to_49 : Landau.recursiveCertificateDataRange 1200 300 160 48 2 = ⟨1545527500626, 207632441580, 133548777535, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 48 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 48 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 49 1) = _
  rw [Landau.Cell48Replay.cell48_certificateDataRange, Landau.Cell49Replay.cell49_certificateDataRange] <;> rfl

theorem cells_50_to_51 : Landau.recursiveCertificateDataRange 1200 300 160 50 2 = ⟨1549973134477, 215401753202, 135237377959, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 50 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 50 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 51 1) = _
  rw [Landau.Cell50Replay.cell50_certificateDataRange, Landau.Cell51Replay.cell51_certificateDataRange] <;> rfl

theorem cells_44_to_47 : Landau.recursiveCertificateDataRange 1200 300 160 44 4 = ⟨3077424456820, 391683369911, 262096623296, 4⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 44 2 2).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 44 2)
    (Landau.recursiveCertificateDataRange 1200 300 160 46 2) = _
  rw [cells_44_to_45, cells_46_to_47] <;> rfl

theorem cells_48_to_51 : Landau.recursiveCertificateDataRange 1200 300 160 48 4 = ⟨3095500635103, 423034194782, 268786155494, 4⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 48 2 2).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 48 2)
    (Landau.recursiveCertificateDataRange 1200 300 160 50 2) = _
  rw [cells_48_to_49, cells_50_to_51] <;> rfl

theorem cells_44_to_51 : Landau.recursiveCertificateDataRange 1200 300 160 44 8 = ⟨6172925091923, 814717564693, 530882778790, 8⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 44 4 4).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 44 4)
    (Landau.recursiveCertificateDataRange 1200 300 160 48 4) = _
  rw [cells_44_to_47, cells_48_to_51] <;> rfl

end Landau.Cells44Through51
