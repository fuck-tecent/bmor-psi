import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRangeAdd.Partition
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells382Part383.Cell382
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells382Part383.Cell383

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells382Part383 :
    Landau.recursiveCertificateDataRange 1200 300 160 382 2 = ⟨1433327279483, 751981576049, 850287618709, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 382 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 382 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 383 1) = _
  rw [Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells382Part383.Cell382, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells382Part383.Cell383] <;> rfl
