import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRangeAdd.Partition
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells406Part407.Cell406
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells406Part407.Cell407

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells406Part407 :
    Landau.recursiveCertificateDataRange 1200 300 160 406 2 = ⟨1389389096301, 768125382239, 964940160602, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 406 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 406 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 407 1) = _
  rw [Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells406Part407.Cell406, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells406Part407.Cell407] <;> rfl
