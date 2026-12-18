import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRangeAdd.Partition
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell752
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell753
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell754
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell755
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell756
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell757
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell758
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell759
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell760
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell761
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell762
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell763
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell764
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell765
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell766
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell767

set_option maxRecDepth 10000 in
theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells752Through767 :
    Landau.recursiveCertificateDataRange 1200 300 160 752 16 = ⟨0, 6955160902019, 58043014519835, 0⟩ := by
  have segment1 := Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell752
  have segment2 : Landau.recursiveCertificateDataRange 1200 300 160 752 2 = ⟨0, 873450028627, 6927470332589, 0⟩ := by
    rewrite [Landau.recursiveCertificateDataRange_add 1200 300 160 752 1 1]
    rewrite [segment1, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell753]
    rfl
  have segment3 : Landau.recursiveCertificateDataRange 1200 300 160 752 3 = ⟨0, 1309820978296, 10423836862102, 0⟩ := by
    rewrite [Landau.recursiveCertificateDataRange_add 1200 300 160 752 2 1]
    rewrite [segment2, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell754]
    rfl
  have segment4 : Landau.recursiveCertificateDataRange 1200 300 160 752 4 = ⟨0, 1745713807132, 13944039244311, 0⟩ := by
    rewrite [Landau.recursiveCertificateDataRange_add 1200 300 160 752 3 1]
    rewrite [segment3, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell755]
    rfl
  have segment5 : Landau.recursiveCertificateDataRange 1200 300 160 752 5 = ⟨0, 2181459832333, 17486899888534, 0⟩ := by
    rewrite [Landau.recursiveCertificateDataRange_add 1200 300 160 752 4 1]
    rewrite [segment4, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell756]
    rfl
  have segment6 : Landau.recursiveCertificateDataRange 1200 300 160 752 6 = ⟨0, 2616998964740, 21053955388225, 0⟩ := by
    rewrite [Landau.recursiveCertificateDataRange_add 1200 300 160 752 5 1]
    rewrite [segment5, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell757]
    rfl
  have segment7 : Landau.recursiveCertificateDataRange 1200 300 160 752 7 = ⟨0, 3052348972100, 24643523725306, 0⟩ := by
    rewrite [Landau.recursiveCertificateDataRange_add 1200 300 160 752 6 1]
    rewrite [segment6, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell758]
    rfl
  have segment8 : Landau.recursiveCertificateDataRange 1200 300 160 752 8 = ⟨0, 3487317004354, 28257617647337, 0⟩ := by
    rewrite [Landau.recursiveCertificateDataRange_add 1200 300 160 752 7 1]
    rewrite [segment7, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell759]
    rfl
  have segment9 : Landau.recursiveCertificateDataRange 1200 300 160 752 9 = ⟨0, 3921828339633, 31894597160081, 0⟩ := by
    rewrite [Landau.recursiveCertificateDataRange_add 1200 300 160 752 8 1]
    rewrite [segment8, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell760]
    rfl
  have segment10 : Landau.recursiveCertificateDataRange 1200 300 160 752 10 = ⟨0, 4356172699310, 35556505453326, 0⟩ := by
    rewrite [Landau.recursiveCertificateDataRange_add 1200 300 160 752 9 1]
    rewrite [segment9, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell761]
    rfl
  have segment11 : Landau.recursiveCertificateDataRange 1200 300 160 752 11 = ⟨0, 4790281996064, 39242188249725, 0⟩ := by
    rewrite [Landau.recursiveCertificateDataRange_add 1200 300 160 752 10 1]
    rewrite [segment10, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell762]
    rfl
  have segment12 : Landau.recursiveCertificateDataRange 1200 300 160 752 12 = ⟨0, 5223814356169, 42953213138896, 0⟩ := by
    rewrite [Landau.recursiveCertificateDataRange_add 1200 300 160 752 11 1]
    rewrite [segment11, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell763]
    rfl
  have segment13 : Landau.recursiveCertificateDataRange 1200 300 160 752 13 = ⟨0, 5657165223411, 46687862083125, 0⟩ := by
    rewrite [Landau.recursiveCertificateDataRange_add 1200 300 160 752 12 1]
    rewrite [segment12, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell764]
    rfl
  have segment14 : Landau.recursiveCertificateDataRange 1200 300 160 752 14 = ⟨0, 6090320154307, 50448202739831, 0⟩ := by
    rewrite [Landau.recursiveCertificateDataRange_add 1200 300 160 752 13 1]
    rewrite [segment13, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell765]
    rfl
  have segment15 : Landau.recursiveCertificateDataRange 1200 300 160 752 15 = ⟨0, 6523236475269, 54232566707206, 0⟩ := by
    rewrite [Landau.recursiveCertificateDataRange_add 1200 300 160 752 14 1]
    rewrite [segment14, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell766]
    rfl
  have segment16 : Landau.recursiveCertificateDataRange 1200 300 160 752 16 = ⟨0, 6955160902019, 58043014519835, 0⟩ := by
    rewrite [Landau.recursiveCertificateDataRange_add 1200 300 160 752 15 1]
    rewrite [segment15, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell767]
    rfl
  exact segment16
