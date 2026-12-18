import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRangeAdd.Partition
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells408Part409.Cell408
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells408Part409.Cell409

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells408Part409 :
    Landau.recursiveCertificateDataRange 1200 300 160 408 2 = ⟨1385433604858, 769489757522, 974999505693, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 408 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 408 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 409 1) = _
  rw [Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells408Part409.Cell408, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells408Part409.Cell409] <;> rfl
