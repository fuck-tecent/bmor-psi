import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRangeAdd.Partition
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells402Part403.Cell402
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells402Part403.Cell403

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells402Part403 :
    Landau.recursiveCertificateDataRange 1200 300 160 402 2 = ⟨1396786965817, 765460603235, 944637017735, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 402 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 402 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 403 1) = _
  rw [Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells402Part403.Cell402, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells402Part403.Cell403] <;> rfl
