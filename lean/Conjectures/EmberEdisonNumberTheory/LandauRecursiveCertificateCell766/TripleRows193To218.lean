import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell1.ChunkReduction
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell766.TripleRows193To218.Rows193To196
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell766.TripleRows193To218.Rows197To200
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell766.TripleRows193To218.Rows201To204
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell766.TripleRows193To218.Rows205To208
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell766.TripleRows193To218.Rows209To212
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell766.TripleRows193To218.Rows213To216
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell766.TripleRows193To218.Rows217To218

namespace Landau.WholeCell766TripleRows193To218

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
theorem rows : Landau.weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 192 26 = 364833933264 := by
  have slice192 : weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 192 4 = 55234567173 := Landau.WholeCell766TripleRows193To218.rows193To196
  have slice196 : weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 196 4 = 55545286835 := Landau.WholeCell766TripleRows193To218.rows197To200
  have total200 : weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 192 8 = 110779854008 :=
    join 192 4 4 _ _ slice192 slice196
  have slice200 : weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 200 4 = 55797663006 := Landau.WholeCell766TripleRows193To218.rows201To204
  have total204 : weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 192 12 = 166577517014 :=
    join 192 8 4 _ _ total200 slice200
  have slice204 : weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 204 4 = 55991568988 := Landau.WholeCell766TripleRows193To218.rows205To208
  have total208 : weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 192 16 = 222569086002 :=
    join 192 12 4 _ _ total204 slice204
  have slice208 : weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 208 4 = 56276666819 := Landau.WholeCell766TripleRows193To218.rows209To212
  have total212 : weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 192 20 = 278845752821 :=
    join 192 16 4 _ _ total208 slice208
  have slice212 : weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 212 4 = 57111065882 := Landau.WholeCell766TripleRows193To218.rows213To216
  have total216 : weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 192 24 = 335956818703 :=
    join 192 20 4 _ _ total212 slice212
  have slice216 : weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 216 2 = 28877114561 := Landau.WholeCell766TripleRows193To218.rows217To218
  have total218 : weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 192 26 = 364833933264 :=
    join 192 24 2 _ _ total216 slice216
  exact total218

end Landau.WholeCell766TripleRows193To218

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell766.TripleRows193To218 : Landau.weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 192 26 = 364833933264 := Landau.WholeCell766TripleRows193To218.rows
