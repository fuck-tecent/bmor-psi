import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRangeAdd.Partition
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells374Part375.Cell374
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells374Part375.Cell375

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells374Part375 :
    Landau.recursiveCertificateDataRange 1200 300 160 374 2 = ⟨1447627975606, 746773221169, 815318066147, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 374 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 374 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 375 1) = _
  rw [Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells374Part375.Cell374, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells374Part375.Cell375] <;> rfl
