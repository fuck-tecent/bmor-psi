import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell1.ChunkReduction
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell6.Cell6Leaves

namespace Landau.Cell6Replay

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell6_recursiveCellData :
    Landau.recursiveCellData 1200 300 160 6 = ⟨717462429336, 13809272930, 50602269819⟩ := by
  dsimp only [Landau.recursiveCellData]
  have hcut : ¬(122 * 12 * 1200 ≤ 100 * (14 * 1200 + 6) ∨ 1200 ≤ 6 + 1) := by decide
  have hwidth : ¬(4 * 1200 + 5 * 6 - 3 = 0) := by decide
  rw [if_neg hcut, if_neg hwidth]
  rw [Landau.cell6_triple_eq, Landau.cell6_tail_eq] <;> decide +kernel

private theorem recursiveCertificateDataRange_one
    (n b steps start : ℕ) :
    Landau.recursiveCertificateDataRange n b steps start 1 =
      (let cell := Landau.recursiveCellData n b steps start
       { savingSum := 0 + cell.saving
         tailSum := 0 + cell.tail
         a3Sum := 0 + cell.a3
         positive := 0 + if 0 < cell.saving then 1 else 0 }) := rfl

theorem cell6_certificateDataRange :
    Landau.recursiveCertificateDataRange 1200 300 160 6 1 =
      ⟨717462429336, 13809272930, 50602269819, 1⟩ := by
  rw [recursiveCertificateDataRange_one, cell6_recursiveCellData] <;> decide +kernel

end Landau.Cell6Replay
