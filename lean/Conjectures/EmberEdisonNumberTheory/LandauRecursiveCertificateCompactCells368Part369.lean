import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRangeAdd.Partition
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells368Part369.Cell368
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells368Part369.Cell369

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells368Part369 :
    Landau.recursiveCertificateDataRange 1200 300 160 368 2 = ⟨1457956792440, 742760841665, 789946831845, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 368 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 368 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 369 1) = _
  rw [Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells368Part369.Cell368, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells368Part369.Cell369] <;> rfl
