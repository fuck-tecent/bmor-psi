import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell765.Support

namespace Landau.CertificateCell765Replay

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk0 : recursiveTailChunk (recursiveAlphaBounds 765 1200) 160 0 8 = 105790761072 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 765 1200) 160 0 8 = 105790761072 := by
    decide +kernel
  exact (tailFast 0 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk8 : recursiveTailChunk (recursiveAlphaBounds 765 1200) 160 8 8 = 91420843059 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 765 1200) 160 8 8 = 91420843059 := by
    decide +kernel
  exact (tailFast 8 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk16 : recursiveTailChunk (recursiveAlphaBounds 765 1200) 160 16 8 = 76890576677 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 765 1200) 160 16 8 = 76890576677 := by
    decide +kernel
  exact (tailFast 16 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk24 : recursiveTailChunk (recursiveAlphaBounds 765 1200) 160 24 8 = 62159901395 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 765 1200) 160 24 8 = 62159901395 := by
    decide +kernel
  exact (tailFast 24 8).trans checked

set_option maxRecDepth 10000 in
theorem tailRows1To32 : recursiveTailChunk (recursiveAlphaBounds 765 1200) 160 0 32 = 336262082203 := by
  have h16 : recursiveTailChunk (recursiveAlphaBounds 765 1200) 160 0 16 = 197211604131 :=
    tailJoin 0 8 8 105790761072 91420843059 tailChunk0 tailChunk8
  have h24 : recursiveTailChunk (recursiveAlphaBounds 765 1200) 160 0 24 = 274102180808 :=
    tailJoin 0 16 8 197211604131 76890576677 h16 tailChunk16
  have h32 : recursiveTailChunk (recursiveAlphaBounds 765 1200) 160 0 32 = 336262082203 :=
    tailJoin 0 24 8 274102180808 62159901395 h24 tailChunk24
  exact h32

end Landau.CertificateCell765Replay
