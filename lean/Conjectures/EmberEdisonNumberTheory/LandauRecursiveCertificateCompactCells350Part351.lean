import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRangeAdd.Partition
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells350Part351.Cell350
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells350Part351.Cell351

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells350Part351 :
    Landau.recursiveCertificateDataRange 1200 300 160 350 2 = ⟨1488439911429, 730880358704, 718718239174, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 350 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 350 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 351 1) = _
  rw [Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells350Part351.Cell350, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells350Part351.Cell351] <;> rfl
