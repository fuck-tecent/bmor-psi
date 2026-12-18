import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRangeAdd.Partition
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells380Part381.Cell380
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells380Part381.Cell381

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells380Part381 :
    Landau.recursiveCertificateDataRange 1200 300 160 380 2 = ⟨1436997771774, 750643106884, 841509291932, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 380 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 380 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 381 1) = _
  rw [Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells380Part381.Cell380, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells380Part381.Cell381] <;> rfl
