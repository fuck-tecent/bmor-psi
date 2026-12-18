import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell736.Support

namespace Landau.CertificateCell736Replay

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk0 : recursiveTailChunk (recursiveAlphaBounds 736 1200) 160 0 8 = 103420678599 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 736 1200) 160 0 8 = 103420678599 := by
    decide +kernel
  exact (tailFast 0 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk8 : recursiveTailChunk (recursiveAlphaBounds 736 1200) 160 8 8 = 90171922473 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 736 1200) 160 8 8 = 90171922473 := by
    decide +kernel
  exact (tailFast 8 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk16 : recursiveTailChunk (recursiveAlphaBounds 736 1200) 160 16 8 = 76744125866 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 736 1200) 160 16 8 = 76744125866 := by
    decide +kernel
  exact (tailFast 16 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk24 : recursiveTailChunk (recursiveAlphaBounds 736 1200) 160 24 8 = 63026396479 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 736 1200) 160 24 8 = 63026396479 := by
    decide +kernel
  exact (tailFast 24 8).trans checked

set_option maxRecDepth 10000 in
theorem tailRows1To32 : recursiveTailChunk (recursiveAlphaBounds 736 1200) 160 0 32 = 333363123417 := by
  have h16 : recursiveTailChunk (recursiveAlphaBounds 736 1200) 160 0 16 = 193592601072 :=
    tailJoin 0 8 8 103420678599 90171922473 tailChunk0 tailChunk8
  have h24 : recursiveTailChunk (recursiveAlphaBounds 736 1200) 160 0 24 = 270336726938 :=
    tailJoin 0 16 8 193592601072 76744125866 h16 tailChunk16
  have h32 : recursiveTailChunk (recursiveAlphaBounds 736 1200) 160 0 32 = 333363123417 :=
    tailJoin 0 24 8 270336726938 63026396479 h24 tailChunk24
  exact h32

end Landau.CertificateCell736Replay
