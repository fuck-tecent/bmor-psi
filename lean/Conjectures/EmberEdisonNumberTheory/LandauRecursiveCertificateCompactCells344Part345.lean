import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRangeAdd.Partition
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells344Part345.Cell344
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells344Part345.Cell345

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells344Part345 :
    Landau.recursiveCertificateDataRange 1200 300 160 344 2 = ⟨1498401351733, 726877510782, 696563851019, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 344 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 344 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 345 1) = _
  rw [Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells344Part345.Cell344, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells344Part345.Cell345] <;> rfl
