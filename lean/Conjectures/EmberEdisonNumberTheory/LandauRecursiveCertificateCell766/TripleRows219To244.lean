import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell1.ChunkReduction
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell766.TripleRows219To244.Rows219To222
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell766.TripleRows219To244.Rows223To226
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell766.TripleRows219To244.Rows227To230
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell766.TripleRows219To244.Rows231To234
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell766.TripleRows219To244.Rows235To238
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell766.TripleRows219To244.Rows239To242
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell766.TripleRows219To244.Rows243To244

namespace Landau.WholeCell766TripleRows219To244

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
theorem rows : Landau.weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 218 26 = 393120716790 := by
  have slice218 : weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 218 4 = 58378531178 := Landau.WholeCell766TripleRows219To244.rows219To222
  have slice222 : weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 222 4 = 59186127267 := Landau.WholeCell766TripleRows219To244.rows223To226
  have total226 : weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 218 8 = 117564658445 :=
    join 218 4 4 _ _ slice218 slice222
  have slice226 : weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 226 4 = 59964386608 := Landau.WholeCell766TripleRows219To244.rows227To230
  have total230 : weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 218 12 = 177529045053 :=
    join 218 8 4 _ _ total226 slice226
  have slice230 : weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 230 4 = 60713821108 := Landau.WholeCell766TripleRows219To244.rows231To234
  have total234 : weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 218 16 = 238242866161 :=
    join 218 12 4 _ _ total230 slice230
  have slice234 : weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 234 4 = 61434865919 := Landau.WholeCell766TripleRows219To244.rows235To238
  have total238 : weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 218 20 = 299677732080 :=
    join 218 16 4 _ _ total234 slice234
  have slice238 : weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 238 4 = 62127859804 := Landau.WholeCell766TripleRows219To244.rows239To242
  have total242 : weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 218 24 = 361805591884 :=
    join 218 20 4 _ _ total238 slice238
  have slice242 : weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 242 2 = 31315124906 := Landau.WholeCell766TripleRows219To244.rows243To244
  have total244 : weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 218 26 = 393120716790 :=
    join 218 24 2 _ _ total242 slice242
  exact total244

end Landau.WholeCell766TripleRows219To244

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell766.TripleRows219To244 : Landau.weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 218 26 = 393120716790 := Landau.WholeCell766TripleRows219To244.rows
