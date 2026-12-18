import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRangeAdd.Partition
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell512
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell513
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell514
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell515
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell516
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell517
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell518
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell519
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells520Through522
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell523
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell524
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell525
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell526
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell527

set_option maxRecDepth 10000 in
theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells512Through527 :
    Landau.recursiveCertificateDataRange 1200 300 160 512 16 = ⟨9101159120442, 6769196510681, 14157979630083, 16⟩ := by
  have segment1 := Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell512
  have segment2 : Landau.recursiveCertificateDataRange 1200 300 160 512 2 = ⟨1156594091695, 841268833965, 1703098305056, 2⟩ := by
    rewrite [Landau.recursiveCertificateDataRange_add 1200 300 160 512 1 1]
    rewrite [segment1, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell513]
    rfl
  have segment3 : Landau.recursiveCertificateDataRange 1200 300 160 512 3 = ⟨1732641245006, 1262413971005, 2561365420556, 3⟩ := by
    rewrite [Landau.recursiveCertificateDataRange_add 1200 300 160 512 2 1]
    rewrite [segment2, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell514]
    rfl
  have segment4 : Landau.recursiveCertificateDataRange 1200 300 160 512 4 = ⟨2307883453563, 1683966945013, 3424782135960, 4⟩ := by
    rewrite [Landau.recursiveCertificateDataRange_add 1200 300 160 512 3 1]
    rewrite [segment3, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell515]
    rfl
  have segment5 : Landau.recursiveCertificateDataRange 1200 300 160 512 5 = ⟨2881793186801, 2106057176589, 4292724273530, 5⟩ := by
    rewrite [Landau.recursiveCertificateDataRange_add 1200 300 160 512 4 1]
    rewrite [segment4, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell516]
    rfl
  have segment6 : Landau.recursiveCertificateDataRange 1200 300 160 512 6 = ⟨3454117383985, 2528414430041, 5165242004929, 6⟩ := by
    rewrite [Landau.recursiveCertificateDataRange_add 1200 300 160 512 5 1]
    rewrite [segment5, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell517]
    rfl
  have segment7 : Landau.recursiveCertificateDataRange 1200 300 160 512 7 = ⟨4025024784125, 2951235486637, 6042340507993, 7⟩ := by
    rewrite [Landau.recursiveCertificateDataRange_add 1200 300 160 512 6 1]
    rewrite [segment6, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell518]
    rfl
  have segment8 : Landau.recursiveCertificateDataRange 1200 300 160 512 8 = ⟨4595163518953, 3374521535806, 6924700171173, 8⟩ := by
    rewrite [Landau.recursiveCertificateDataRange_add 1200 300 160 512 7 1]
    rewrite [segment7, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell519]
    rfl
  have segment11 : Landau.recursiveCertificateDataRange 1200 300 160 512 11 = ⟨6295756964118, 4645282295497, 9600360587260, 11⟩ := by
    rewrite [Landau.recursiveCertificateDataRange_add 1200 300 160 512 8 3]
    rewrite [segment8, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells520Through522]
    rfl
  have segment12 : Landau.recursiveCertificateDataRange 1200 300 160 512 12 = ⟨6859738849079, 5069368384068, 10502081678601, 12⟩ := by
    rewrite [Landau.recursiveCertificateDataRange_add 1200 300 160 512 11 1]
    rewrite [segment11, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell523]
    rfl
  have segment13 : Landau.recursiveCertificateDataRange 1200 300 160 512 13 = ⟨7422318667887, 5493990891061, 11408529787851, 13⟩ := by
    rewrite [Landau.recursiveCertificateDataRange_add 1200 300 160 512 12 1]
    rewrite [segment12, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell524]
    rfl
  have segment14 : Landau.recursiveCertificateDataRange 1200 300 160 512 14 = ⟨7983112795190, 5918739201706, 12319766744961, 14⟩ := by
    rewrite [Landau.recursiveCertificateDataRange_add 1200 300 160 512 13 1]
    rewrite [segment13, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell525]
    rfl
  have segment15 : Landau.recursiveCertificateDataRange 1200 300 160 512 15 = ⟨8542911375881, 6343764329219, 13236466761171, 15⟩ := by
    rewrite [Landau.recursiveCertificateDataRange_add 1200 300 160 512 14 1]
    rewrite [segment14, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell526]
    rfl
  have segment16 : Landau.recursiveCertificateDataRange 1200 300 160 512 16 = ⟨9101159120442, 6769196510681, 14157979630083, 16⟩ := by
    rewrite [Landau.recursiveCertificateDataRange_add 1200 300 160 512 15 1]
    rewrite [segment15, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell527]
    rfl
  exact segment16
