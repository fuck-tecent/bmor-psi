import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRangeAdd.Partition
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells342Part343.Cell342
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells342Part343.Cell343

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells342Part343 :
    Landau.recursiveCertificateDataRange 1200 300 160 342 2 = ⟨1501798857029, 725659223989, 689324618300, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 342 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 342 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 343 1) = _
  rw [Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells342Part343.Cell342, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells342Part343.Cell343] <;> rfl
