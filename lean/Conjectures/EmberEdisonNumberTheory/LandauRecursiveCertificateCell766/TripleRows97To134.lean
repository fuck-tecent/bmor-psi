import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell1.ChunkReduction
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell766.TripleRows97To134.Rows97To100
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell766.TripleRows97To134.Rows101To104
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell766.TripleRows97To134.Rows105To108
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell766.TripleRows97To134.Rows109To112
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell766.TripleRows97To134.Rows113To116
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell766.TripleRows97To134.Rows117To120
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell766.TripleRows97To134.Rows121To124
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell766.TripleRows97To134.Rows125To128
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell766.TripleRows97To134.Rows129To132
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell766.TripleRows97To134.Rows133To134

namespace Landau.WholeCell766TripleRows97To134

private theorem addChunks (start left right : Nat) :
    weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) start (left + right) =
      weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) start left +
        weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) (start + left) right := by
  unfold weightedTripleChunk
  simpa only [Nat.add_assoc] using
    range_map_sum_add (fun j => weightedTripleRowTerm 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) (start + j + 1)) left right

private theorem join (start left right x y : Nat)
    (hleft : weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) start left = x)
    (hright : weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) (start + left) right = y) :
    weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) start (left + right) = x + y :=
  (addChunks start left right).trans <|
    (congrArg (fun value => value + weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) (start + left) right) hleft).trans
      (congrArg (Nat.add x) hright)

set_option maxRecDepth 10000 in
theorem rows : Landau.weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 96 38 = 360385855791 := by
  have slice96 : weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 96 4 = 32855393935 := Landau.WholeCell766TripleRows97To134.rows97To100
  have slice100 : weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 100 4 = 34088646191 := Landau.WholeCell766TripleRows97To134.rows101To104
  have total104 : weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 96 8 = 66944040126 :=
    join 96 4 4 _ _ slice96 slice100
  have slice104 : weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 104 4 = 35304709623 := Landau.WholeCell766TripleRows97To134.rows105To108
  have total108 : weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 96 12 = 102248749749 :=
    join 96 8 4 _ _ total104 slice104
  have slice108 : weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 108 4 = 36505650859 := Landau.WholeCell766TripleRows97To134.rows109To112
  have total112 : weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 96 16 = 138754400608 :=
    join 96 12 4 _ _ total108 slice108
  have slice112 : weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 112 4 = 37691834097 := Landau.WholeCell766TripleRows97To134.rows113To116
  have total116 : weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 96 20 = 176446234705 :=
    join 96 16 4 _ _ total112 slice112
  have slice116 : weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 116 4 = 38863924087 := Landau.WholeCell766TripleRows97To134.rows117To120
  have total120 : weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 96 24 = 215310158792 :=
    join 96 20 4 _ _ total116 slice116
  have slice120 : weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 120 4 = 40022855741 := Landau.WholeCell766TripleRows97To134.rows121To124
  have total124 : weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 96 28 = 255333014533 :=
    join 96 24 4 _ _ total120 slice120
  have slice124 : weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 124 4 = 41169844129 := Landau.WholeCell766TripleRows97To134.rows125To128
  have total128 : weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 96 32 = 296502858662 :=
    join 96 28 4 _ _ total124 slice124
  have slice128 : weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 128 4 = 42306384515 := Landau.WholeCell766TripleRows97To134.rows129To132
  have total132 : weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 96 36 = 338809243177 :=
    join 96 32 4 _ _ total128 slice128
  have slice132 : weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 132 2 = 21576612614 := Landau.WholeCell766TripleRows97To134.rows133To134
  have total134 : weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 96 38 = 360385855791 :=
    join 96 36 2 _ _ total132 slice132
  exact total134

end Landau.WholeCell766TripleRows97To134

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell766.TripleRows97To134 : Landau.weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 96 38 = 360385855791 := Landau.WholeCell766TripleRows97To134.rows
