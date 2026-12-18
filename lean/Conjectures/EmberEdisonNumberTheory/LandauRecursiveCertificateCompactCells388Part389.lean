import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRangeAdd.Partition
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells388Part389.Cell388
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells388Part389.Cell389

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells388Part389 :
    Landau.recursiveCertificateDataRange 1200 300 160 388 2 = ⟨1422667841205, 756063442799, 877597311432, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 388 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 388 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 389 1) = _
  rw [Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells388Part389.Cell388, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells388Part389.Cell389] <;> rfl
