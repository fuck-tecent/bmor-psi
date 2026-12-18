import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRangeAdd.Partition
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell766.TailTotal
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell766.TripleTotal

namespace Landau.WholeCell766

private theorem data : recursiveCellData 1200 300 160 766 = ⟨0, 432916320962, 3784363967375⟩ := by
  dsimp only [recursiveCellData]
  have hcut : ¬ (122 * 12 * 1200 ≤ 100 * (14 * 1200 + 766) ∨ 1200 ≤ 766 + 1) := by decide
  have hwidth : 4 * 1200 + 5 * 766 - 3 ≠ 0 := by decide
  rewrite [if_neg hcut, if_neg hwidth, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell766.TripleTotal, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell766.TailTotal]
  decide +kernel

theorem oneCell (start : Nat) :
    recursiveCertificateDataRange 1200 300 160 start 1 =
      (let cell := recursiveCellData 1200 300 160 start
       RecursiveCertificateData.mk (0 + cell.saving) (0 + cell.tail) (0 + cell.a3)
         (0 + if 0 < cell.saving then 1 else 0)) := rfl

end Landau.WholeCell766

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell766 :
    Landau.recursiveCertificateDataRange 1200 300 160 766 1 = ⟨0, 432916320962, 3784363967375, 0⟩ := by
  rewrite [Landau.WholeCell766.oneCell 766]
  rewrite [Landau.WholeCell766.data]
  rfl
