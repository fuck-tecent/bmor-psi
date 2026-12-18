import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell745.Support

namespace Landau.CertificateCell745Replay

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk0 : recursiveTailChunk (recursiveAlphaBounds 745 1200) 160 0 8 = 104110601660 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 745 1200) 160 0 8 = 104110601660 := by
    decide +kernel
  exact (tailFast 0 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk8 : recursiveTailChunk (recursiveAlphaBounds 745 1200) 160 8 8 = 90549729683 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 745 1200) 160 8 8 = 90549729683 := by
    decide +kernel
  exact (tailFast 8 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk16 : recursiveTailChunk (recursiveAlphaBounds 745 1200) 160 16 8 = 76840087099 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 745 1200) 160 16 8 = 76840087099 := by
    decide +kernel
  exact (tailFast 16 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk24 : recursiveTailChunk (recursiveAlphaBounds 745 1200) 160 24 8 = 62869872439 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 745 1200) 160 24 8 = 62869872439 := by
    decide +kernel
  exact (tailFast 24 8).trans checked

set_option maxRecDepth 10000 in
theorem tailRows1To32 : recursiveTailChunk (recursiveAlphaBounds 745 1200) 160 0 32 = 334370290881 := by
  have h16 : recursiveTailChunk (recursiveAlphaBounds 745 1200) 160 0 16 = 194660331343 :=
    tailJoin 0 8 8 104110601660 90549729683 tailChunk0 tailChunk8
  have h24 : recursiveTailChunk (recursiveAlphaBounds 745 1200) 160 0 24 = 271500418442 :=
    tailJoin 0 16 8 194660331343 76840087099 h16 tailChunk16
  have h32 : recursiveTailChunk (recursiveAlphaBounds 745 1200) 160 0 32 = 334370290881 :=
    tailJoin 0 24 8 271500418442 62869872439 h24 tailChunk24
  exact h32

end Landau.CertificateCell745Replay
