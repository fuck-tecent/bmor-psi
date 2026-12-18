import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell744.Support

namespace Landau.CertificateCell744Replay

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk32 : recursiveTailChunk (recursiveAlphaBounds 744 1200) 160 32 8 = 48321498396 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 744 1200) 160 32 8 = 48321498396 := by
    decide +kernel
  exact (tailFast 32 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk40 : recursiveTailChunk (recursiveAlphaBounds 744 1200) 160 40 8 = 33576165214 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 744 1200) 160 40 8 = 33576165214 := by
    decide +kernel
  exact (tailFast 40 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk48 : recursiveTailChunk (recursiveAlphaBounds 744 1200) 160 48 8 = 18471021655 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 744 1200) 160 48 8 = 18471021655 := by
    decide +kernel
  exact (tailFast 48 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk56 : recursiveTailChunk (recursiveAlphaBounds 744 1200) 160 56 8 = 4571735937 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 744 1200) 160 56 8 = 4571735937 := by
    decide +kernel
  exact (tailFast 56 8).trans checked

set_option maxRecDepth 10000 in
theorem tailRows33To64 : recursiveTailChunk (recursiveAlphaBounds 744 1200) 160 32 32 = 104940421202 := by
  have h16 : recursiveTailChunk (recursiveAlphaBounds 744 1200) 160 32 16 = 81897663610 :=
    tailJoin 32 8 8 48321498396 33576165214 tailChunk32 tailChunk40
  have h24 : recursiveTailChunk (recursiveAlphaBounds 744 1200) 160 32 24 = 100368685265 :=
    tailJoin 32 16 8 81897663610 18471021655 h16 tailChunk48
  have h32 : recursiveTailChunk (recursiveAlphaBounds 744 1200) 160 32 32 = 104940421202 :=
    tailJoin 32 24 8 100368685265 4571735937 h24 tailChunk56
  exact h32

end Landau.CertificateCell744Replay
