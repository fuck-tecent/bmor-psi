import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell526.Support

namespace Landau.CertificateCell526Replay

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk32 : recursiveTailChunk (recursiveAlphaBounds 526 1200) 160 32 8 = 46299504691 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 526 1200) 160 32 8 = 46299504691 := by
    decide +kernel
  exact (tailFast 32 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk40 : recursiveTailChunk (recursiveAlphaBounds 526 1200) 160 40 8 = 39005782411 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 526 1200) 160 40 8 = 39005782411 := by
    decide +kernel
  exact (tailFast 40 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk48 : recursiveTailChunk (recursiveAlphaBounds 526 1200) 160 48 8 = 31248096098 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 526 1200) 160 48 8 = 31248096098 := by
    decide +kernel
  exact (tailFast 48 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk56 : recursiveTailChunk (recursiveAlphaBounds 526 1200) 160 56 8 = 23422067465 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 526 1200) 160 56 8 = 23422067465 := by
    decide +kernel
  exact (tailFast 56 8).trans checked

set_option maxRecDepth 10000 in
theorem tailRows33To64 : recursiveTailChunk (recursiveAlphaBounds 526 1200) 160 32 32 = 139975450665 := by
  have h16 : recursiveTailChunk (recursiveAlphaBounds 526 1200) 160 32 16 = 85305287102 :=
    tailJoin 32 8 8 46299504691 39005782411 tailChunk32 tailChunk40
  have h24 : recursiveTailChunk (recursiveAlphaBounds 526 1200) 160 32 24 = 116553383200 :=
    tailJoin 32 16 8 85305287102 31248096098 h16 tailChunk48
  have h32 : recursiveTailChunk (recursiveAlphaBounds 526 1200) 160 32 32 = 139975450665 :=
    tailJoin 32 24 8 116553383200 23422067465 h24 tailChunk56
  exact h32

end Landau.CertificateCell526Replay
