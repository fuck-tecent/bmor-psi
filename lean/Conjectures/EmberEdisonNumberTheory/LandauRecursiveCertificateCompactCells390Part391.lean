import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRangeAdd.Partition
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells390Part391.Cell390
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells390Part391.Cell391

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells390Part391 :
    Landau.recursiveCertificateDataRange 1200 300 160 390 2 = ⟨1418770388279, 757266411215, 886748148409, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 390 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 390 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 391 1) = _
  rw [Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells390Part391.Cell390, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells390Part391.Cell391] <;> rfl
