import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRangeAdd.Partition
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells386Part387.Cell386
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells386Part387.Cell387

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells386Part387 :
    Landau.recursiveCertificateDataRange 1200 300 160 386 2 = ⟨1426126146729, 754445487992, 868540361947, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 386 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 386 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 387 1) = _
  rw [Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells386Part387.Cell386, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells386Part387.Cell387] <;> rfl
