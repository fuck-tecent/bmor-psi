import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell1.ChunkReduction
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell766.TripleRows1To52.Rows1To4
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell766.TripleRows1To52.Rows5To8
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell766.TripleRows1To52.Rows9To12
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell766.TripleRows1To52.Rows13To16
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell766.TripleRows1To52.Rows17To20
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell766.TripleRows1To52.Rows21To24
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell766.TripleRows1To52.Rows25To28
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell766.TripleRows1To52.Rows29To32
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell766.TripleRows1To52.Rows33To36
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell766.TripleRows1To52.Rows37To40
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell766.TripleRows1To52.Rows41To44
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell766.TripleRows1To52.Rows45To48
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell766.TripleRows1To52.Rows49To52

namespace Landau.WholeCell766TripleRows1To52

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
theorem rows : Landau.weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 0 52 = 85859129185 := by
  have slice0 : weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 0 4 = 65429701 := Landau.WholeCell766TripleRows1To52.rows1To4
  have slice4 : weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 4 4 = 454686862 := Landau.WholeCell766TripleRows1To52.rows5To8
  have total8 : weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 0 8 = 520116563 :=
    join 0 4 4 _ _ slice0 slice4
  have slice8 : weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 8 4 = 1158203780 := Landau.WholeCell766TripleRows1To52.rows9To12
  have total12 : weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 0 12 = 1678320343 :=
    join 0 8 4 _ _ total8 slice8
  have slice12 : weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 12 4 = 2108814874 := Landau.WholeCell766TripleRows1To52.rows13To16
  have total16 : weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 0 16 = 3787135217 :=
    join 0 12 4 _ _ total12 slice12
  have slice16 : weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 16 4 = 3252008611 := Landau.WholeCell766TripleRows1To52.rows17To20
  have total20 : weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 0 20 = 7039143828 :=
    join 0 16 4 _ _ total16 slice16
  have slice20 : weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 20 4 = 4543447428 := Landau.WholeCell766TripleRows1To52.rows21To24
  have total24 : weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 0 24 = 11582591256 :=
    join 0 20 4 _ _ total20 slice20
  have slice24 : weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 24 4 = 5947009370 := Landau.WholeCell766TripleRows1To52.rows25To28
  have total28 : weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 0 28 = 17529600626 :=
    join 0 24 4 _ _ total24 slice24
  have slice28 : weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 28 4 = 7433233159 := Landau.WholeCell766TripleRows1To52.rows29To32
  have total32 : weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 0 32 = 24962833785 :=
    join 0 28 4 _ _ total28 slice28
  have slice32 : weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 32 4 = 8978077209 := Landau.WholeCell766TripleRows1To52.rows33To36
  have total36 : weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 0 36 = 33940910994 :=
    join 0 32 4 _ _ total32 slice32
  have slice36 : weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 36 4 = 10561924441 := Landau.WholeCell766TripleRows1To52.rows37To40
  have total40 : weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 0 40 = 44502835435 :=
    join 0 36 4 _ _ total36 slice36
  have slice40 : weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 40 4 = 12168780592 := Landau.WholeCell766TripleRows1To52.rows41To44
  have total44 : weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 0 44 = 56671616027 :=
    join 0 40 4 _ _ total40 slice40
  have slice44 : weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 44 4 = 13785625704 := Landau.WholeCell766TripleRows1To52.rows45To48
  have total48 : weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 0 48 = 70457241731 :=
    join 0 44 4 _ _ total44 slice44
  have slice48 : weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 48 4 = 15401887454 := Landau.WholeCell766TripleRows1To52.rows49To52
  have total52 : weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 0 52 = 85859129185 :=
    join 0 48 4 _ _ total48 slice48
  exact total52

end Landau.WholeCell766TripleRows1To52

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell766.TripleRows1To52 : Landau.weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 0 52 = 85859129185 := Landau.WholeCell766TripleRows1To52.rows
