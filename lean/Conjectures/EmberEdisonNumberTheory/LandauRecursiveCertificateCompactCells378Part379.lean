import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRangeAdd.Partition
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells378Part379.Cell378
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells378Part379.Cell379

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells378Part379 :
    Landau.recursiveCertificateDataRange 1200 300 160 378 2 = ⟨1440526663025, 749384914975, 832621714838, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 378 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 378 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 379 1) = _
  rw [Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells378Part379.Cell378, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells378Part379.Cell379] <;> rfl
