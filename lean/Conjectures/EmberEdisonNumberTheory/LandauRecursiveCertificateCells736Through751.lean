import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRangeAdd.Partition
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell736
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell737
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell738
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell739
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell740
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell741
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell742
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell743
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell744
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell745
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell746
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell747
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell748
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell749
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell750
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell751

set_option maxRecDepth 10000 in
theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells736Through751 :
    Landau.recursiveCertificateDataRange 1200 300 160 736 16 = ⟨0, 7032866384211, 52298087375617, 0⟩ := by
  have segment1 := Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell736
  have segment2 : Landau.recursiveCertificateDataRange 1200 300 160 736 2 = ⟨0, 883582142038, 6246919514353, 0⟩ := by
    rewrite [Landau.recursiveCertificateDataRange_add 1200 300 160 736 1 1]
    rewrite [segment1, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell737]
    rfl
  have segment3 : Landau.recursiveCertificateDataRange 1200 300 160 736 3 = ⟨0, 1325044602029, 9400037425784, 0⟩ := by
    rewrite [Landau.recursiveCertificateDataRange_add 1200 300 160 736 2 1]
    rewrite [segment2, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell738]
    rfl
  have segment4 : Landau.recursiveCertificateDataRange 1200 300 160 736 4 = ⟨0, 1766452299133, 12574329756663, 0⟩ := by
    rewrite [Landau.recursiveCertificateDataRange_add 1200 300 160 736 3 1]
    rewrite [segment3, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell739]
    rfl
  have segment5 : Landau.recursiveCertificateDataRange 1200 300 160 736 5 = ⟨0, 2207510845486, 15768639852772, 0⟩ := by
    rewrite [Landau.recursiveCertificateDataRange_add 1200 300 160 736 4 1]
    rewrite [segment4, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell740]
    rfl
  have segment6 : Landau.recursiveCertificateDataRange 1200 300 160 736 6 = ⟨0, 2647788551357, 18982661220877, 0⟩ := by
    rewrite [Landau.recursiveCertificateDataRange_add 1200 300 160 736 5 1]
    rewrite [segment5, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell741]
    rfl
  have segment7 : Landau.recursiveCertificateDataRange 1200 300 160 736 7 = ⟨0, 3087742478593, 22218292315482, 0⟩ := by
    rewrite [Landau.recursiveCertificateDataRange_add 1200 300 160 736 6 1]
    rewrite [segment6, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell742]
    rfl
  have segment8 : Landau.recursiveCertificateDataRange 1200 300 160 736 8 = ⟨0, 3527488789705, 25473925103249, 0⟩ := by
    rewrite [Landau.recursiveCertificateDataRange_add 1200 300 160 736 7 1]
    rewrite [segment7, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell743]
    rfl
  have segment9 : Landau.recursiveCertificateDataRange 1200 300 160 736 9 = ⟨0, 3966619577161, 28751513703770, 0⟩ := by
    rewrite [Landau.recursiveCertificateDataRange_add 1200 300 160 736 8 1]
    rewrite [segment8, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell744]
    rfl
  have segment10 : Landau.recursiveCertificateDataRange 1200 300 160 736 10 = ⟨0, 4405429401295, 32049896238307, 0⟩ := by
    rewrite [Landau.recursiveCertificateDataRange_add 1200 300 160 736 9 1]
    rewrite [segment9, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell745]
    rfl
  have segment11 : Landau.recursiveCertificateDataRange 1200 300 160 736 11 = ⟨0, 4844075580162, 35370559347612, 0⟩ := by
    rewrite [Landau.recursiveCertificateDataRange_add 1200 300 160 736 10 1]
    rewrite [segment10, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell746]
    rfl
  have segment12 : Landau.recursiveCertificateDataRange 1200 300 160 736 12 = ⟨0, 5282443854508, 38711851360669, 0⟩ := by
    rewrite [Landau.recursiveCertificateDataRange_add 1200 300 160 736 11 1]
    rewrite [segment11, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell747]
    rfl
  have segment13 : Landau.recursiveCertificateDataRange 1200 300 160 736 13 = ⟨0, 5720424925871, 42075750553068, 0⟩ := by
    rewrite [Landau.recursiveCertificateDataRange_add 1200 300 160 736 12 1]
    rewrite [segment12, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell748]
    rfl
  have segment14 : Landau.recursiveCertificateDataRange 1200 300 160 736 14 = ⟨0, 6158094171355, 45460614986768, 0⟩ := by
    rewrite [Landau.recursiveCertificateDataRange_add 1200 300 160 736 13 1]
    rewrite [segment13, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell749]
    rfl
  have segment15 : Landau.recursiveCertificateDataRange 1200 300 160 736 15 = ⟨0, 6595678126473, 48868451708499, 0⟩ := by
    rewrite [Landau.recursiveCertificateDataRange_add 1200 300 160 736 14 1]
    rewrite [segment14, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell750]
    rfl
  have segment16 : Landau.recursiveCertificateDataRange 1200 300 160 736 16 = ⟨0, 7032866384211, 52298087375617, 0⟩ := by
    rewrite [Landau.recursiveCertificateDataRange_add 1200 300 160 736 15 1]
    rewrite [segment15, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell751]
    rfl
  exact segment16
