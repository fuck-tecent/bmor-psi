import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell744.Support

namespace Landau.CertificateCell744Replay

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk0 : recursiveTailChunk (recursiveAlphaBounds 744 1200) 160 0 8 = 104005166423 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 744 1200) 160 0 8 = 104005166423 := by
    decide +kernel
  exact (tailFast 0 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk8 : recursiveTailChunk (recursiveAlphaBounds 744 1200) 160 8 8 = 90433689534 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 744 1200) 160 8 8 = 90433689534 := by
    decide +kernel
  exact (tailFast 8 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk16 : recursiveTailChunk (recursiveAlphaBounds 744 1200) 160 16 8 = 76901455044 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 744 1200) 160 16 8 = 76901455044 := by
    decide +kernel
  exact (tailFast 16 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk24 : recursiveTailChunk (recursiveAlphaBounds 744 1200) 160 24 8 = 62850055253 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 744 1200) 160 24 8 = 62850055253 := by
    decide +kernel
  exact (tailFast 24 8).trans checked

set_option maxRecDepth 10000 in
theorem tailRows1To32 : recursiveTailChunk (recursiveAlphaBounds 744 1200) 160 0 32 = 334190366254 := by
  have h16 : recursiveTailChunk (recursiveAlphaBounds 744 1200) 160 0 16 = 194438855957 :=
    tailJoin 0 8 8 104005166423 90433689534 tailChunk0 tailChunk8
  have h24 : recursiveTailChunk (recursiveAlphaBounds 744 1200) 160 0 24 = 271340311001 :=
    tailJoin 0 16 8 194438855957 76901455044 h16 tailChunk16
  have h32 : recursiveTailChunk (recursiveAlphaBounds 744 1200) 160 0 32 = 334190366254 :=
    tailJoin 0 24 8 271340311001 62850055253 h24 tailChunk24
  exact h32

end Landau.CertificateCell744Replay
