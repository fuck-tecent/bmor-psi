import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell758.Support

namespace Landau.CertificateCell758Replay

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk32 : recursiveTailChunk (recursiveAlphaBounds 758 1200) 160 32 8 = 47440050006 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 758 1200) 160 32 8 = 47440050006 := by
    decide +kernel
  exact (tailFast 32 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk40 : recursiveTailChunk (recursiveAlphaBounds 758 1200) 160 40 8 = 32016647465 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 758 1200) 160 40 8 = 32016647465 := by
    decide +kernel
  exact (tailFast 40 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk48 : recursiveTailChunk (recursiveAlphaBounds 758 1200) 160 48 8 = 17021085803 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 758 1200) 160 48 8 = 17021085803 := by
    decide +kernel
  exact (tailFast 48 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk56 : recursiveTailChunk (recursiveAlphaBounds 758 1200) 160 56 8 = 2992857000 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 758 1200) 160 56 8 = 2992857000 := by
    decide +kernel
  exact (tailFast 56 8).trans checked

set_option maxRecDepth 10000 in
theorem tailRows33To64 : recursiveTailChunk (recursiveAlphaBounds 758 1200) 160 32 32 = 99470640274 := by
  have h16 : recursiveTailChunk (recursiveAlphaBounds 758 1200) 160 32 16 = 79456697471 :=
    tailJoin 32 8 8 47440050006 32016647465 tailChunk32 tailChunk40
  have h24 : recursiveTailChunk (recursiveAlphaBounds 758 1200) 160 32 24 = 96477783274 :=
    tailJoin 32 16 8 79456697471 17021085803 h16 tailChunk48
  have h32 : recursiveTailChunk (recursiveAlphaBounds 758 1200) 160 32 32 = 99470640274 :=
    tailJoin 32 24 8 96477783274 2992857000 h24 tailChunk56
  exact h32

end Landau.CertificateCell758Replay
