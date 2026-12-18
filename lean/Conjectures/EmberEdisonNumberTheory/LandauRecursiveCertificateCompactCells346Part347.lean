import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRangeAdd.Partition
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells346Part347.Cell346
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells346Part347.Cell347

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells346Part347 :
    Landau.recursiveCertificateDataRange 1200 300 160 346 2 = ⟨1495156525408, 728265927608, 703877202837, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 346 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 346 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 347 1) = _
  rw [Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells346Part347.Cell346, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells346Part347.Cell347] <;> rfl
