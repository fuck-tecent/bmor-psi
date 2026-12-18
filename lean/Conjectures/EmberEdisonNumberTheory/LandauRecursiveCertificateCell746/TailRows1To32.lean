import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell746.Support

namespace Landau.CertificateCell746Replay

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk0 : recursiveTailChunk (recursiveAlphaBounds 746 1200) 160 0 8 = 104269348010 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 746 1200) 160 0 8 = 104269348010 := by
    decide +kernel
  exact (tailFast 0 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk8 : recursiveTailChunk (recursiveAlphaBounds 746 1200) 160 8 8 = 90668086198 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 746 1200) 160 8 8 = 90668086198 := by
    decide +kernel
  exact (tailFast 8 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk16 : recursiveTailChunk (recursiveAlphaBounds 746 1200) 160 16 8 = 76845202276 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 746 1200) 160 16 8 = 76845202276 := by
    decide +kernel
  exact (tailFast 16 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk24 : recursiveTailChunk (recursiveAlphaBounds 746 1200) 160 24 8 = 62746708914 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 746 1200) 160 24 8 = 62746708914 := by
    decide +kernel
  exact (tailFast 24 8).trans checked

set_option maxRecDepth 10000 in
theorem tailRows1To32 : recursiveTailChunk (recursiveAlphaBounds 746 1200) 160 0 32 = 334529345398 := by
  have h16 : recursiveTailChunk (recursiveAlphaBounds 746 1200) 160 0 16 = 194937434208 :=
    tailJoin 0 8 8 104269348010 90668086198 tailChunk0 tailChunk8
  have h24 : recursiveTailChunk (recursiveAlphaBounds 746 1200) 160 0 24 = 271782636484 :=
    tailJoin 0 16 8 194937434208 76845202276 h16 tailChunk16
  have h32 : recursiveTailChunk (recursiveAlphaBounds 746 1200) 160 0 32 = 334529345398 :=
    tailJoin 0 24 8 271782636484 62746708914 h24 tailChunk24
  exact h32

end Landau.CertificateCell746Replay
