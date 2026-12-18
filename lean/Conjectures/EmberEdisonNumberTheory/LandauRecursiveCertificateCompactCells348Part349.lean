import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRangeAdd.Partition
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells348Part349.Cell348
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells348Part349.Cell349

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells348Part349 :
    Landau.recursiveCertificateDataRange 1200 300 160 348 2 = ⟨1491746774604, 729513133665, 711259452879, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 348 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 348 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 349 1) = _
  rw [Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells348Part349.Cell348, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells348Part349.Cell349] <;> rfl
