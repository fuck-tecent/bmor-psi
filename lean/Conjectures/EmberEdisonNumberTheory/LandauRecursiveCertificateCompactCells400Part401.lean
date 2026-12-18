import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRangeAdd.Partition
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells400Part401.Cell400
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells400Part401.Cell401

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells400Part401 :
    Landau.recursiveCertificateDataRange 1200 300 160 400 2 = ⟨1400580150132, 764009707877, 934891404087, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 400 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 400 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 401 1) = _
  rw [Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells400Part401.Cell400, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells400Part401.Cell401] <;> rfl
