import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRangeAdd.Partition
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells398Part399.Cell398
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells398Part399.Cell399

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells398Part399 :
    Landau.recursiveCertificateDataRange 1200 300 160 398 2 = ⟨1404244394208, 762695523131, 925006901775, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 398 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 398 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 399 1) = _
  rw [Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells398Part399.Cell398, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells398Part399.Cell399] <;> rfl
