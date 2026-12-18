import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell1.ChunkReduction
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell766.TripleRows135To164.Rows135To138
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell766.TripleRows135To164.Rows139To142
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell766.TripleRows135To164.Rows143To146
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell766.TripleRows135To164.Rows147To150
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell766.TripleRows135To164.Rows151To154
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell766.TripleRows135To164.Rows155To158
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell766.TripleRows135To164.Rows159To162
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell766.TripleRows135To164.Rows163To164

namespace Landau.WholeCell766TripleRows135To164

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
theorem rows : Landau.weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 134 30 = 355651644936 := by
  have slice134 : weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 134 4 = 43995628670 := Landau.WholeCell766TripleRows135To164.rows135To138
  have slice138 : weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 138 4 = 45112107199 := Landau.WholeCell766TripleRows135To164.rows139To142
  have total142 : weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 134 8 = 89107735869 :=
    join 134 4 4 _ _ slice134 slice138
  have slice142 : weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 142 4 = 46203927763 := Landau.WholeCell766TripleRows135To164.rows143To146
  have total146 : weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 134 12 = 135311663632 :=
    join 134 8 4 _ _ total142 slice142
  have slice146 : weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 146 4 = 47265986639 := Landau.WholeCell766TripleRows135To164.rows147To150
  have total150 : weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 134 16 = 182577650271 :=
    join 134 12 4 _ _ total146 slice146
  have slice150 : weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 150 4 = 48289302212 := Landau.WholeCell766TripleRows135To164.rows151To154
  have total154 : weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 134 20 = 230866952483 :=
    join 134 16 4 _ _ total150 slice150
  have slice154 : weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 154 4 = 49249758676 := Landau.WholeCell766TripleRows135To164.rows155To158
  have total158 : weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 134 24 = 280116711159 :=
    join 134 20 4 _ _ total154 slice154
  have slice158 : weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 158 4 = 50145815436 := Landau.WholeCell766TripleRows135To164.rows159To162
  have total162 : weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 134 28 = 330262526595 :=
    join 134 24 4 _ _ total158 slice158
  have slice162 : weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 162 2 = 25389118341 := Landau.WholeCell766TripleRows135To164.rows163To164
  have total164 : weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 134 30 = 355651644936 :=
    join 134 28 2 _ _ total162 slice162
  exact total164

end Landau.WholeCell766TripleRows135To164

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell766.TripleRows135To164 : Landau.weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 134 30 = 355651644936 := Landau.WholeCell766TripleRows135To164.rows
