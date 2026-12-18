import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRangeAdd.Partition
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells370Part371.Cell370
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells370Part371.Cell371

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells370Part371 :
    Landau.recursiveCertificateDataRange 1200 300 160 370 2 = ⟨1454625000623, 744142227008, 798364461204, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 370 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 370 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 371 1) = _
  rw [Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells370Part371.Cell370, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells370Part371.Cell371] <;> rfl
