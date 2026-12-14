import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell1.ChunkReduction
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell3.Cell3Leaves

namespace Landau.Cell3Replay

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell3_recursiveCellData :
    Landau.recursiveCellData 1200 300 160 3 = ⟨712989015562, 6928615396, 49578815800⟩ := by
  dsimp only [Landau.recursiveCellData]
  have hcut : ¬(122 * 12 * 1200 ≤ 100 * (14 * 1200 + 3) ∨ 1200 ≤ 3 + 1) := by decide
  have hwidth : ¬(4 * 1200 + 5 * 3 - 3 = 0) := by decide
  rw [if_neg hcut, if_neg hwidth]
  rw [Landau.cell3_triple_eq, Landau.cell3_tail_eq] <;> decide +kernel

private theorem recursiveCertificateDataRange_one
    (n b steps start : ℕ) :
    Landau.recursiveCertificateDataRange n b steps start 1 =
      (let cell := Landau.recursiveCellData n b steps start
       { savingSum := 0 + cell.saving
         tailSum := 0 + cell.tail
         a3Sum := 0 + cell.a3
         positive := 0 + if 0 < cell.saving then 1 else 0 }) := rfl

theorem cell3_certificateDataRange :
    Landau.recursiveCertificateDataRange 1200 300 160 3 1 =
      ⟨712989015562, 6928615396, 49578815800, 1⟩ := by
  rw [recursiveCertificateDataRange_one, cell3_recursiveCellData] <;> decide +kernel

end Landau.Cell3Replay
