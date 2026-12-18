import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRangeAdd.Partition
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells376Part377.Cell376
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells376Part377.Cell377

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells376Part377 :
    Landau.recursiveCertificateDataRange 1200 300 160 376 2 = ⟨1443866668345, 747956443234, 823826850902, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 376 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 376 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 377 1) = _
  rw [Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells376Part377.Cell376, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells376Part377.Cell377] <;> rfl
