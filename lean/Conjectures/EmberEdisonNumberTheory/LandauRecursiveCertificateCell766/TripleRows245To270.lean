import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell1.ChunkReduction
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell766.TripleRows245To270.Rows245To248
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell766.TripleRows245To270.Rows249To252
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell766.TripleRows245To270.Rows253To256
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell766.TripleRows245To270.Rows257To260
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell766.TripleRows245To270.Rows261To264
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell766.TripleRows245To270.Rows265To268
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell766.TripleRows245To270.Rows269To270

namespace Landau.WholeCell766TripleRows245To270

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
theorem rows : Landau.weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 244 26 = 420649928888 := by
  have slice244 : weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 244 4 = 63115483696 := Landau.WholeCell766TripleRows245To270.rows245To248
  have slice248 : weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 248 4 = 63739698913 := Landau.WholeCell766TripleRows245To270.rows249To252
  have total252 : weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 244 8 = 126855182609 :=
    join 244 4 4 _ _ slice244 slice248
  have slice252 : weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 252 4 = 64336768947 := Landau.WholeCell766TripleRows245To270.rows253To256
  have total256 : weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 244 12 = 191191951556 :=
    join 244 8 4 _ _ total252 slice252
  have slice256 : weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 256 4 = 64906850326 := Landau.WholeCell766TripleRows245To270.rows257To260
  have total260 : weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 244 16 = 256098801882 :=
    join 244 12 4 _ _ total256 slice256
  have slice260 : weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 260 4 = 65450019979 := Landau.WholeCell766TripleRows245To270.rows261To264
  have total264 : weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 244 20 = 321548821861 :=
    join 244 16 4 _ _ total260 slice260
  have slice264 : weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 264 4 = 65966401533 := Landau.WholeCell766TripleRows245To270.rows265To268
  have total268 : weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 244 24 = 387515223394 :=
    join 244 20 4 _ _ total264 slice264
  have slice268 : weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 268 2 = 33134705494 := Landau.WholeCell766TripleRows245To270.rows269To270
  have total270 : weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 244 26 = 420649928888 :=
    join 244 24 2 _ _ total268 slice268
  exact total270

end Landau.WholeCell766TripleRows245To270

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell766.TripleRows245To270 : Landau.weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 244 26 = 420649928888 := Landau.WholeCell766TripleRows245To270.rows
