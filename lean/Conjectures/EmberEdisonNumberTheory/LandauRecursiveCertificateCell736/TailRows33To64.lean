import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell736.Support

namespace Landau.CertificateCell736Replay

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk32 : recursiveTailChunk (recursiveAlphaBounds 736 1200) 160 32 8 = 48863172939 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 736 1200) 160 32 8 = 48863172939 := by
    decide +kernel
  exact (tailFast 32 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk40 : recursiveTailChunk (recursiveAlphaBounds 736 1200) 160 40 8 = 34409026816 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 736 1200) 160 40 8 = 34409026816 := by
    decide +kernel
  exact (tailFast 40 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk48 : recursiveTailChunk (recursiveAlphaBounds 736 1200) 160 48 8 = 19901486760 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 736 1200) 160 48 8 = 19901486760 := by
    decide +kernel
  exact (tailFast 48 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk56 : recursiveTailChunk (recursiveAlphaBounds 736 1200) 160 56 8 = 5449538966 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 736 1200) 160 56 8 = 5449538966 := by
    decide +kernel
  exact (tailFast 56 8).trans checked

set_option maxRecDepth 10000 in
theorem tailRows33To64 : recursiveTailChunk (recursiveAlphaBounds 736 1200) 160 32 32 = 108623225481 := by
  have h16 : recursiveTailChunk (recursiveAlphaBounds 736 1200) 160 32 16 = 83272199755 :=
    tailJoin 32 8 8 48863172939 34409026816 tailChunk32 tailChunk40
  have h24 : recursiveTailChunk (recursiveAlphaBounds 736 1200) 160 32 24 = 103173686515 :=
    tailJoin 32 16 8 83272199755 19901486760 h16 tailChunk48
  have h32 : recursiveTailChunk (recursiveAlphaBounds 736 1200) 160 32 32 = 108623225481 :=
    tailJoin 32 24 8 103173686515 5449538966 h24 tailChunk56
  exact h32

end Landau.CertificateCell736Replay
