import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRangeAdd.Partition
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells340Part341.Cell340
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells340Part341.Cell341

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells340Part341 :
    Landau.recursiveCertificateDataRange 1200 300 160 340 2 = ⟨1504754437035, 724123419021, 682051521743, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 340 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 340 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 341 1) = _
  rw [Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells340Part341.Cell340, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells340Part341.Cell341] <;> rfl
