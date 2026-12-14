import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell1.ChunkReduction
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell7.Cell7Leaves

namespace Landau.Cell7Replay

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell7_recursiveCellData :
    Landau.recursiveCellData 1200 300 160 7 = ⟨718936354747, 16086734361, 50946741686⟩ := by
  dsimp only [Landau.recursiveCellData]
  have hcut : ¬(122 * 12 * 1200 ≤ 100 * (14 * 1200 + 7) ∨ 1200 ≤ 7 + 1) := by decide
  have hwidth : ¬(4 * 1200 + 5 * 7 - 3 = 0) := by decide
  rw [if_neg hcut, if_neg hwidth]
  rw [Landau.cell7_triple_eq, Landau.cell7_tail_eq] <;> decide +kernel

private theorem recursiveCertificateDataRange_one
    (n b steps start : ℕ) :
    Landau.recursiveCertificateDataRange n b steps start 1 =
      (let cell := Landau.recursiveCellData n b steps start
       { savingSum := 0 + cell.saving
         tailSum := 0 + cell.tail
         a3Sum := 0 + cell.a3
         positive := 0 + if 0 < cell.saving then 1 else 0 }) := rfl

theorem cell7_certificateDataRange :
    Landau.recursiveCertificateDataRange 1200 300 160 7 1 =
      ⟨718936354747, 16086734361, 50946741686, 1⟩ := by
  rw [recursiveCertificateDataRange_one, cell7_recursiveCellData] <;> decide +kernel

end Landau.Cell7Replay
