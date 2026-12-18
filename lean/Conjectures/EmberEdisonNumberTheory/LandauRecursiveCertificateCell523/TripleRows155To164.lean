import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell523.Support

namespace Landau.CertificateCell523Replay

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tripleChunk154 : weightedTripleChunk 1200 300 523 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 523 - 3) (72 * 1200 * 300)) 154 4 = 10643181559 := by
  have checked : Landau.CertificateCell523Replay.OrderedCover.tripleChunk 1200 300 523 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 523 - 3) (72 * 1200 * 300)) 154 4 = 10643181559 := by
    decide +kernel
  exact (Landau.CertificateCell523Replay.OrderedCover.tripleChunk_eq 1200 300 523 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 523 - 3) (72 * 1200 * 300)) 154 4).symm.trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tripleChunk158 : weightedTripleChunk 1200 300 523 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 523 - 3) (72 * 1200 * 300)) 158 4 = 11016283198 := by
  have checked : Landau.CertificateCell523Replay.OrderedCover.tripleChunk 1200 300 523 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 523 - 3) (72 * 1200 * 300)) 158 4 = 11016283198 := by
    decide +kernel
  exact (Landau.CertificateCell523Replay.OrderedCover.tripleChunk_eq 1200 300 523 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 523 - 3) (72 * 1200 * 300)) 158 4).symm.trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tripleChunk162 : weightedTripleChunk 1200 300 523 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 523 - 3) (72 * 1200 * 300)) 162 2 = 5645056901 := by
  have checked : Landau.CertificateCell523Replay.OrderedCover.tripleChunk 1200 300 523 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 523 - 3) (72 * 1200 * 300)) 162 2 = 5645056901 := by
    decide +kernel
  exact (Landau.CertificateCell523Replay.OrderedCover.tripleChunk_eq 1200 300 523 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 523 - 3) (72 * 1200 * 300)) 162 2).symm.trans checked

set_option maxRecDepth 10000 in
theorem tripleRows155To164 : weightedTripleChunk 1200 300 523 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 523 - 3) (72 * 1200 * 300)) 154 10 = 27304521658 := by
  have h8 : weightedTripleChunk 1200 300 523 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 523 - 3) (72 * 1200 * 300)) 154 8 = 21659464757 :=
    tripleJoin 154 4 4 10643181559 11016283198 tripleChunk154 tripleChunk158
  have h10 : weightedTripleChunk 1200 300 523 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 523 - 3) (72 * 1200 * 300)) 154 10 = 27304521658 :=
    tripleJoin 154 8 2 21659464757 5645056901 h8 tripleChunk162
  exact h10

end Landau.CertificateCell523Replay
