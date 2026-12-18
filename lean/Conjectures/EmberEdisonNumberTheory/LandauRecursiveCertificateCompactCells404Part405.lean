import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRangeAdd.Partition
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells404Part405.Cell404
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells404Part405.Cell405

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells404Part405 :
    Landau.recursiveCertificateDataRange 1200 300 160 404 2 = ⟨1392830540945, 766788437498, 954470738201, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 404 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 404 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 405 1) = _
  rw [Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells404Part405.Cell404, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells404Part405.Cell405] <;> rfl
