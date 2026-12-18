import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRangeAdd.Partition
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells392Part393.Cell392
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells392Part393.Cell393

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells392Part393 :
    Landau.recursiveCertificateDataRange 1200 300 160 392 2 = ⟨1415165478460, 758560697556, 896219661223, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 392 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 392 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 393 1) = _
  rw [Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells392Part393.Cell392, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells392Part393.Cell393] <;> rfl
