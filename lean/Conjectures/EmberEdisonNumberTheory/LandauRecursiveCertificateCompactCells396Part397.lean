import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRangeAdd.Partition
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells396Part397.Cell396
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells396Part397.Cell397

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells396Part397 :
    Landau.recursiveCertificateDataRange 1200 300 160 396 2 = ⟨1407907426054, 761400242835, 915227541198, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 396 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 396 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 397 1) = _
  rw [Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells396Part397.Cell396, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells396Part397.Cell397] <;> rfl
