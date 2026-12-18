import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRangeAdd.Partition
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells336Part337.Cell336
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells336Part337.Cell337

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells336Part337 :
    Landau.recursiveCertificateDataRange 1200 300 160 336 2 = ⟨1511202398186, 721537014757, 667824508300, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 336 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 336 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 337 1) = _
  rw [Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells336Part337.Cell336, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells336Part337.Cell337] <;> rfl
