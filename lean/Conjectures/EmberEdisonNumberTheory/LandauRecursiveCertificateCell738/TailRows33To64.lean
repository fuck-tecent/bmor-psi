import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell738.Support

namespace Landau.CertificateCell738Replay

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk32 : recursiveTailChunk (recursiveAlphaBounds 738 1200) 160 32 8 = 48771324229 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 738 1200) 160 32 8 = 48771324229 := by
    decide +kernel
  exact (tailFast 32 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk40 : recursiveTailChunk (recursiveAlphaBounds 738 1200) 160 40 8 = 34260682745 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 738 1200) 160 40 8 = 34260682745 := by
    decide +kernel
  exact (tailFast 40 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk48 : recursiveTailChunk (recursiveAlphaBounds 738 1200) 160 48 8 = 19693055527 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 738 1200) 160 48 8 = 19693055527 := by
    decide +kernel
  exact (tailFast 48 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk56 : recursiveTailChunk (recursiveAlphaBounds 738 1200) 160 56 8 = 5247046182 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 738 1200) 160 56 8 = 5247046182 := by
    decide +kernel
  exact (tailFast 56 8).trans checked

set_option maxRecDepth 10000 in
theorem tailRows33To64 : recursiveTailChunk (recursiveAlphaBounds 738 1200) 160 32 32 = 107972108683 := by
  have h16 : recursiveTailChunk (recursiveAlphaBounds 738 1200) 160 32 16 = 83032006974 :=
    tailJoin 32 8 8 48771324229 34260682745 tailChunk32 tailChunk40
  have h24 : recursiveTailChunk (recursiveAlphaBounds 738 1200) 160 32 24 = 102725062501 :=
    tailJoin 32 16 8 83032006974 19693055527 h16 tailChunk48
  have h32 : recursiveTailChunk (recursiveAlphaBounds 738 1200) 160 32 32 = 107972108683 :=
    tailJoin 32 24 8 102725062501 5247046182 h24 tailChunk56
  exact h32

end Landau.CertificateCell738Replay
