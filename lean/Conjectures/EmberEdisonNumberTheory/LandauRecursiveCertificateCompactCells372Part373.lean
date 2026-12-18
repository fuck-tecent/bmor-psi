import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRangeAdd.Partition
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells372Part373.Cell372
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells372Part373.Cell373

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells372Part373 :
    Landau.recursiveCertificateDataRange 1200 300 160 372 2 = ⟨1451079018176, 745307249362, 806890520135, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 372 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 372 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 373 1) = _
  rw [Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells372Part373.Cell372, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells372Part373.Cell373] <;> rfl
