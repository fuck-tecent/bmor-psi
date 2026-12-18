import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell1.ChunkReduction
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell766.TripleRows165To192.Rows165To168
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell766.TripleRows165To192.Rows169To172
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell766.TripleRows165To192.Rows173To176
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell766.TripleRows165To192.Rows177To180
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell766.TripleRows165To192.Rows181To184
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell766.TripleRows165To192.Rows185To188
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell766.TripleRows165To192.Rows189To192

namespace Landau.WholeCell766TripleRows165To192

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
theorem rows : Landau.weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 164 28 = 372915069617 := by
  have slice164 : weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 164 4 = 51371209549 := Landau.WholeCell766TripleRows165To192.rows165To168
  have slice168 : weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 168 4 = 52109731922 := Landau.WholeCell766TripleRows165To192.rows169To172
  have total172 : weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 164 8 = 103480941471 :=
    join 164 4 4 _ _ slice164 slice168
  have slice172 : weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 172 4 = 52785531860 := Landau.WholeCell766TripleRows165To192.rows173To176
  have total176 : weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 164 12 = 156266473331 :=
    join 164 8 4 _ _ total172 slice172
  have slice176 : weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 176 4 = 53398258028 := Landau.WholeCell766TripleRows165To192.rows177To180
  have total180 : weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 164 16 = 209664731359 :=
    join 164 12 4 _ _ total176 slice176
  have slice180 : weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 180 4 = 53948254064 := Landau.WholeCell766TripleRows165To192.rows181To184
  have total184 : weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 164 20 = 263612985423 :=
    join 164 16 4 _ _ total180 slice180
  have slice184 : weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 184 4 = 54436822821 := Landau.WholeCell766TripleRows165To192.rows185To188
  have total188 : weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 164 24 = 318049808244 :=
    join 164 20 4 _ _ total184 slice184
  have slice188 : weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 188 4 = 54865261373 := Landau.WholeCell766TripleRows165To192.rows189To192
  have total192 : weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 164 28 = 372915069617 :=
    join 164 24 4 _ _ total188 slice188
  exact total192

end Landau.WholeCell766TripleRows165To192

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell766.TripleRows165To192 : Landau.weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 164 28 = 372915069617 := Landau.WholeCell766TripleRows165To192.rows
