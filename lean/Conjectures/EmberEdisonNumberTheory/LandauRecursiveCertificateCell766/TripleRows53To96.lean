import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell1.ChunkReduction
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell766.TripleRows53To96.Rows53To56
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell766.TripleRows53To96.Rows57To60
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell766.TripleRows53To96.Rows61To64
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell766.TripleRows53To96.Rows65To68
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell766.TripleRows53To96.Rows69To72
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell766.TripleRows53To96.Rows73To76
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell766.TripleRows53To96.Rows77To80
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell766.TripleRows53To96.Rows81To84
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell766.TripleRows53To96.Rows85To88
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell766.TripleRows53To96.Rows89To92
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell766.TripleRows53To96.Rows93To96

namespace Landau.WholeCell766TripleRows53To96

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
theorem rows : Landau.weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 52 44 = 269987194114 := by
  have slice52 : weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 52 4 = 17009011867 := Landau.WholeCell766TripleRows53To96.rows53To56
  have slice56 : weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 56 4 = 18600112207 := Landau.WholeCell766TripleRows53To96.rows57To60
  have total60 : weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 52 8 = 35609124074 :=
    join 52 4 4 _ _ slice52 slice56
  have slice60 : weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 60 4 = 20169680891 := Landau.WholeCell766TripleRows53To96.rows61To64
  have total64 : weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 52 12 = 55778804965 :=
    join 52 8 4 _ _ total60 slice60
  have slice64 : weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 64 4 = 21713352441 := Landau.WholeCell766TripleRows53To96.rows65To68
  have total68 : weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 52 16 = 77492157406 :=
    join 52 12 4 _ _ total64 slice64
  have slice68 : weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 68 4 = 23227707871 := Landau.WholeCell766TripleRows53To96.rows69To72
  have total72 : weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 52 20 = 100719865277 :=
    join 52 16 4 _ _ total68 slice68
  have slice72 : weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 72 4 = 24710112871 := Landau.WholeCell766TripleRows53To96.rows73To76
  have total76 : weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 52 24 = 125429978148 :=
    join 52 20 4 _ _ total72 slice72
  have slice76 : weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 76 4 = 26158583652 := Landau.WholeCell766TripleRows53To96.rows77To80
  have total80 : weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 52 28 = 151588561800 :=
    join 52 24 4 _ _ total76 slice76
  have slice80 : weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 80 4 = 27571675463 := Landau.WholeCell766TripleRows53To96.rows81To84
  have total84 : weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 52 32 = 179160237263 :=
    join 52 28 4 _ _ total80 slice80
  have slice84 : weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 84 4 = 28948389802 := Landau.WholeCell766TripleRows53To96.rows85To88
  have total88 : weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 52 36 = 208108627065 :=
    join 52 32 4 _ _ total84 slice84
  have slice88 : weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 88 4 = 30288097041 := Landau.WholeCell766TripleRows53To96.rows89To92
  have total92 : weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 52 40 = 238396724106 :=
    join 52 36 4 _ _ total88 slice88
  have slice92 : weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 92 4 = 31590470008 := Landau.WholeCell766TripleRows53To96.rows93To96
  have total96 : weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 52 44 = 269987194114 :=
    join 52 40 4 _ _ total92 slice92
  exact total96

end Landau.WholeCell766TripleRows53To96

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell766.TripleRows53To96 : Landau.weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 52 44 = 269987194114 := Landau.WholeCell766TripleRows53To96.rows
