import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell512.Support

namespace Landau.CertificateCell512Replay

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tripleChunk154 : weightedTripleChunk 1200 300 512 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 512 - 3) (72 * 1200 * 300)) 154 4 = 10082902808 := by
  have checked : Landau.CertificateCell512Replay.OrderedCover.tripleChunk 1200 300 512 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 512 - 3) (72 * 1200 * 300)) 154 4 = 10082902808 := by
    decide +kernel
  exact (Landau.CertificateCell512Replay.OrderedCover.tripleChunk_eq 1200 300 512 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 512 - 3) (72 * 1200 * 300)) 154 4).symm.trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tripleChunk158 : weightedTripleChunk 1200 300 512 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 512 - 3) (72 * 1200 * 300)) 158 4 = 10432022922 := by
  have checked : Landau.CertificateCell512Replay.OrderedCover.tripleChunk 1200 300 512 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 512 - 3) (72 * 1200 * 300)) 158 4 = 10432022922 := by
    decide +kernel
  exact (Landau.CertificateCell512Replay.OrderedCover.tripleChunk_eq 1200 300 512 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 512 - 3) (72 * 1200 * 300)) 158 4).symm.trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tripleChunk162 : weightedTripleChunk 1200 300 512 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 512 - 3) (72 * 1200 * 300)) 162 2 = 5344131135 := by
  have checked : Landau.CertificateCell512Replay.OrderedCover.tripleChunk 1200 300 512 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 512 - 3) (72 * 1200 * 300)) 162 2 = 5344131135 := by
    decide +kernel
  exact (Landau.CertificateCell512Replay.OrderedCover.tripleChunk_eq 1200 300 512 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 512 - 3) (72 * 1200 * 300)) 162 2).symm.trans checked

set_option maxRecDepth 10000 in
theorem tripleRows155To164 : weightedTripleChunk 1200 300 512 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 512 - 3) (72 * 1200 * 300)) 154 10 = 25859056865 := by
  have h8 : weightedTripleChunk 1200 300 512 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 512 - 3) (72 * 1200 * 300)) 154 8 = 20514925730 :=
    tripleJoin 154 4 4 10082902808 10432022922 tripleChunk154 tripleChunk158
  have h10 : weightedTripleChunk 1200 300 512 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 512 - 3) (72 * 1200 * 300)) 154 10 = 25859056865 :=
    tripleJoin 154 8 2 20514925730 5344131135 h8 tripleChunk162
  exact h10

end Landau.CertificateCell512Replay
