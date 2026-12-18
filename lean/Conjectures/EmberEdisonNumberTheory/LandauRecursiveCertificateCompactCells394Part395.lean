import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRangeAdd.Partition
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells394Part395.Cell394
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells394Part395.Cell395

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells394Part395 :
    Landau.recursiveCertificateDataRange 1200 300 160 394 2 = ⟨1411636463251, 759958216114, 905784708876, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 394 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 394 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 395 1) = _
  rw [Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells394Part395.Cell394, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells394Part395.Cell395] <;> rfl
