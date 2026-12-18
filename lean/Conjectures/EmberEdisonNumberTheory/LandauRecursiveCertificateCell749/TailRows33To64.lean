import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell749.Support

namespace Landau.CertificateCell749Replay

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk32 : recursiveTailChunk (recursiveAlphaBounds 749 1200) 160 32 8 = 48106711343 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 749 1200) 160 32 8 = 48106711343 := by
    decide +kernel
  exact (tailFast 32 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk40 : recursiveTailChunk (recursiveAlphaBounds 749 1200) 160 40 8 = 32950360468 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 749 1200) 160 40 8 = 32950360468 := by
    decide +kernel
  exact (tailFast 40 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk48 : recursiveTailChunk (recursiveAlphaBounds 749 1200) 160 48 8 = 17959284242 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 749 1200) 160 48 8 = 17959284242 := by
    decide +kernel
  exact (tailFast 48 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk56 : recursiveTailChunk (recursiveAlphaBounds 749 1200) 160 56 8 = 3819970626 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 749 1200) 160 56 8 = 3819970626 := by
    decide +kernel
  exact (tailFast 56 8).trans checked

set_option maxRecDepth 10000 in
theorem tailRows33To64 : recursiveTailChunk (recursiveAlphaBounds 749 1200) 160 32 32 = 102836326679 := by
  have h16 : recursiveTailChunk (recursiveAlphaBounds 749 1200) 160 32 16 = 81057071811 :=
    tailJoin 32 8 8 48106711343 32950360468 tailChunk32 tailChunk40
  have h24 : recursiveTailChunk (recursiveAlphaBounds 749 1200) 160 32 24 = 99016356053 :=
    tailJoin 32 16 8 81057071811 17959284242 h16 tailChunk48
  have h32 : recursiveTailChunk (recursiveAlphaBounds 749 1200) 160 32 32 = 102836326679 :=
    tailJoin 32 24 8 99016356053 3819970626 h24 tailChunk56
  exact h32

end Landau.CertificateCell749Replay
