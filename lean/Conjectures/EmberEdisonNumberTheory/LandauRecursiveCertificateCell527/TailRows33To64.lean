import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell527.Support

namespace Landau.CertificateCell527Replay

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk32 : recursiveTailChunk (recursiveAlphaBounds 527 1200) 160 32 8 = 46379136512 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 527 1200) 160 32 8 = 46379136512 := by
    decide +kernel
  exact (tailFast 32 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk40 : recursiveTailChunk (recursiveAlphaBounds 527 1200) 160 40 8 = 38994947183 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 527 1200) 160 40 8 = 38994947183 := by
    decide +kernel
  exact (tailFast 40 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk48 : recursiveTailChunk (recursiveAlphaBounds 527 1200) 160 48 8 = 31206027831 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 527 1200) 160 48 8 = 31206027831 := by
    decide +kernel
  exact (tailFast 48 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk56 : recursiveTailChunk (recursiveAlphaBounds 527 1200) 160 56 8 = 23418567721 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 527 1200) 160 56 8 = 23418567721 := by
    decide +kernel
  exact (tailFast 56 8).trans checked

set_option maxRecDepth 10000 in
theorem tailRows33To64 : recursiveTailChunk (recursiveAlphaBounds 527 1200) 160 32 32 = 139998679247 := by
  have h16 : recursiveTailChunk (recursiveAlphaBounds 527 1200) 160 32 16 = 85374083695 :=
    tailJoin 32 8 8 46379136512 38994947183 tailChunk32 tailChunk40
  have h24 : recursiveTailChunk (recursiveAlphaBounds 527 1200) 160 32 24 = 116580111526 :=
    tailJoin 32 16 8 85374083695 31206027831 h16 tailChunk48
  have h32 : recursiveTailChunk (recursiveAlphaBounds 527 1200) 160 32 32 = 139998679247 :=
    tailJoin 32 24 8 116580111526 23418567721 h24 tailChunk56
  exact h32

end Landau.CertificateCell527Replay
