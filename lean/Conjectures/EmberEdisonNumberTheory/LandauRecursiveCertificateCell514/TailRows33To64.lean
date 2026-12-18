import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell514.Support

namespace Landau.CertificateCell514Replay

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk32 : recursiveTailChunk (recursiveAlphaBounds 514 1200) 160 32 8 = 45836789478 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 514 1200) 160 32 8 = 45836789478 := by
    decide +kernel
  exact (tailFast 32 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk40 : recursiveTailChunk (recursiveAlphaBounds 514 1200) 160 40 8 = 38536976213 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 514 1200) 160 40 8 = 38536976213 := by
    decide +kernel
  exact (tailFast 40 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk48 : recursiveTailChunk (recursiveAlphaBounds 514 1200) 160 48 8 = 31311728944 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 514 1200) 160 48 8 = 31311728944 := by
    decide +kernel
  exact (tailFast 48 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk56 : recursiveTailChunk (recursiveAlphaBounds 514 1200) 160 56 8 = 23843666037 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 514 1200) 160 56 8 = 23843666037 := by
    decide +kernel
  exact (tailFast 56 8).trans checked

set_option maxRecDepth 10000 in
theorem tailRows33To64 : recursiveTailChunk (recursiveAlphaBounds 514 1200) 160 32 32 = 139529160672 := by
  have h16 : recursiveTailChunk (recursiveAlphaBounds 514 1200) 160 32 16 = 84373765691 :=
    tailJoin 32 8 8 45836789478 38536976213 tailChunk32 tailChunk40
  have h24 : recursiveTailChunk (recursiveAlphaBounds 514 1200) 160 32 24 = 115685494635 :=
    tailJoin 32 16 8 84373765691 31311728944 h16 tailChunk48
  have h32 : recursiveTailChunk (recursiveAlphaBounds 514 1200) 160 32 32 = 139529160672 :=
    tailJoin 32 24 8 115685494635 23843666037 h24 tailChunk56
  exact h32

end Landau.CertificateCell514Replay
