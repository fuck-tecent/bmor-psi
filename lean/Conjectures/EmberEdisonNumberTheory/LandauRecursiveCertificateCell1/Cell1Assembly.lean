import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell1.ChunkReduction
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell1.Cell1Leaves

namespace Landau.Cell1Replay

/-!
# Assembly of the cell-1 certificate

The two heavy subterms of `recursiveCellData 1200 300 160 1` are replaced by
the chunk reductions from `CellEntry.Cell1Leaves`; the remaining arithmetic is
the cheap closed part of the cell.
-/

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell1_recursiveCellData :
    Landau.recursiveCellData 1200 300 160 1 = ⟨709978228344, 2315919230, 48904607799⟩ := by
  dsimp only [Landau.recursiveCellData]
  have hcut : ¬(122 * 12 * 1200 ≤ 100 * (14 * 1200 + 1) ∨ 1200 ≤ 1 + 1) := by decide
  have hwidth : ¬(4 * 1200 + 5 * 1 - 3 = 0) := by decide
  rw [if_neg hcut, if_neg hwidth]
  rw [Landau.cell1_triple_eq, Landau.cell1_tail_eq] <;> decide +kernel

private theorem recursiveCertificateDataRange_one
    (n b steps start : ℕ) :
    Landau.recursiveCertificateDataRange n b steps start 1 =
      (let cell := Landau.recursiveCellData n b steps start
       { savingSum := 0 + cell.saving
         tailSum := 0 + cell.tail
         a3Sum := 0 + cell.a3
         positive := 0 + if 0 < cell.saving then 1 else 0 }) := rfl

theorem cell1_certificateDataRange :
    Landau.recursiveCertificateDataRange 1200 300 160 1 1 =
      ⟨709978228344, 2315919230, 48904607799, 1⟩ := by
  rw [recursiveCertificateDataRange_one, cell1_recursiveCellData] <;> decide +kernel

end Landau.Cell1Replay
