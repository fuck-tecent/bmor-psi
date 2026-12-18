import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell525.Support

namespace Landau.CertificateCell525Replay

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk32 : recursiveTailChunk (recursiveAlphaBounds 525 1200) 160 32 8 = 46285025146 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 525 1200) 160 32 8 = 46285025146 := by
    decide +kernel
  exact (tailFast 32 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk40 : recursiveTailChunk (recursiveAlphaBounds 525 1200) 160 40 8 = 38951091248 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 525 1200) 160 40 8 = 38951091248 := by
    decide +kernel
  exact (tailFast 40 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk48 : recursiveTailChunk (recursiveAlphaBounds 525 1200) 160 48 8 = 31221676949 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 525 1200) 160 48 8 = 31221676949 := by
    decide +kernel
  exact (tailFast 48 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk56 : recursiveTailChunk (recursiveAlphaBounds 525 1200) 160 56 8 = 23494655131 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 525 1200) 160 56 8 = 23494655131 := by
    decide +kernel
  exact (tailFast 56 8).trans checked

set_option maxRecDepth 10000 in
theorem tailRows33To64 : recursiveTailChunk (recursiveAlphaBounds 525 1200) 160 32 32 = 139952448474 := by
  have h16 : recursiveTailChunk (recursiveAlphaBounds 525 1200) 160 32 16 = 85236116394 :=
    tailJoin 32 8 8 46285025146 38951091248 tailChunk32 tailChunk40
  have h24 : recursiveTailChunk (recursiveAlphaBounds 525 1200) 160 32 24 = 116457793343 :=
    tailJoin 32 16 8 85236116394 31221676949 h16 tailChunk48
  have h32 : recursiveTailChunk (recursiveAlphaBounds 525 1200) 160 32 32 = 139952448474 :=
    tailJoin 32 24 8 116457793343 23494655131 h24 tailChunk56
  exact h32

end Landau.CertificateCell525Replay
