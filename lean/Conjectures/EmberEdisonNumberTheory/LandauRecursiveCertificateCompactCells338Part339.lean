import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRangeAdd.Partition
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells338Part339.Cell338
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells338Part339.Cell339

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells338Part339 :
    Landau.recursiveCertificateDataRange 1200 300 160 338 2 = ⟨1508192133536, 723093659632, 674844024523, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 338 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 338 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 339 1) = _
  rw [Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells338Part339.Cell338, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells338Part339.Cell339] <;> rfl
