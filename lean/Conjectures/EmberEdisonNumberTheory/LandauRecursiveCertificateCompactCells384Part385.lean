import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRangeAdd.Partition
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells384Part385.Cell384
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells384Part385.Cell385

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells384Part385 :
    Landau.recursiveCertificateDataRange 1200 300 160 384 2 = ⟨1429738535192, 753424569439, 859157124407, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 384 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 384 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 385 1) = _
  rw [Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells384Part385.Cell384, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells384Part385.Cell385] <;> rfl
