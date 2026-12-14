import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell1.ChunkReduction
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell2.Cell2Leaves

namespace Landau.Cell2Replay

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell2_recursiveCellData :
    Landau.recursiveCellData 1200 300 160 2 = ⟨711484598985, 4623435587, 49240425155⟩ := by
  dsimp only [Landau.recursiveCellData]
  have hcut : ¬(122 * 12 * 1200 ≤ 100 * (14 * 1200 + 2) ∨ 1200 ≤ 2 + 1) := by decide
  have hwidth : ¬(4 * 1200 + 5 * 2 - 3 = 0) := by decide
  rw [if_neg hcut, if_neg hwidth]
  rw [Landau.cell2_triple_eq, Landau.cell2_tail_eq] <;> decide +kernel

private theorem recursiveCertificateDataRange_one
    (n b steps start : ℕ) :
    Landau.recursiveCertificateDataRange n b steps start 1 =
      (let cell := Landau.recursiveCellData n b steps start
       { savingSum := 0 + cell.saving
         tailSum := 0 + cell.tail
         a3Sum := 0 + cell.a3
         positive := 0 + if 0 < cell.saving then 1 else 0 }) := rfl

theorem cell2_certificateDataRange :
    Landau.recursiveCertificateDataRange 1200 300 160 2 1 =
      ⟨711484598985, 4623435587, 49240425155, 1⟩ := by
  rw [recursiveCertificateDataRange_one, cell2_recursiveCellData] <;> decide +kernel

end Landau.Cell2Replay
