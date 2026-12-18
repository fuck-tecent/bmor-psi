import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell764.Support

namespace Landau.CertificateCell764Replay

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk0 : recursiveTailChunk (recursiveAlphaBounds 764 1200) 160 0 8 = 105666796959 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 764 1200) 160 0 8 = 105666796959 := by
    decide +kernel
  exact (tailFast 0 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk8 : recursiveTailChunk (recursiveAlphaBounds 764 1200) 160 8 8 = 91302601287 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 764 1200) 160 8 8 = 91302601287 := by
    decide +kernel
  exact (tailFast 8 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk16 : recursiveTailChunk (recursiveAlphaBounds 764 1200) 160 16 8 = 76970659582 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 764 1200) 160 16 8 = 76970659582 := by
    decide +kernel
  exact (tailFast 16 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk24 : recursiveTailChunk (recursiveAlphaBounds 764 1200) 160 24 8 = 62200265251 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 764 1200) 160 24 8 = 62200265251 := by
    decide +kernel
  exact (tailFast 24 8).trans checked

set_option maxRecDepth 10000 in
theorem tailRows1To32 : recursiveTailChunk (recursiveAlphaBounds 764 1200) 160 0 32 = 336140323079 := by
  have h16 : recursiveTailChunk (recursiveAlphaBounds 764 1200) 160 0 16 = 196969398246 :=
    tailJoin 0 8 8 105666796959 91302601287 tailChunk0 tailChunk8
  have h24 : recursiveTailChunk (recursiveAlphaBounds 764 1200) 160 0 24 = 273940057828 :=
    tailJoin 0 16 8 196969398246 76970659582 h16 tailChunk16
  have h32 : recursiveTailChunk (recursiveAlphaBounds 764 1200) 160 0 32 = 336140323079 :=
    tailJoin 0 24 8 273940057828 62200265251 h24 tailChunk24
  exact h32

end Landau.CertificateCell764Replay
