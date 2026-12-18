import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell761.Support

namespace Landau.CertificateCell761Replay

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk0 : recursiveTailChunk (recursiveAlphaBounds 761 1200) 160 0 8 = 105490286764 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 761 1200) 160 0 8 = 105490286764 := by
    decide +kernel
  exact (tailFast 0 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk8 : recursiveTailChunk (recursiveAlphaBounds 761 1200) 160 8 8 = 91271303867 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 761 1200) 160 8 8 = 91271303867 := by
    decide +kernel
  exact (tailFast 8 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk16 : recursiveTailChunk (recursiveAlphaBounds 761 1200) 160 16 8 = 76910682687 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 761 1200) 160 16 8 = 76910682687 := by
    decide +kernel
  exact (tailFast 16 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk24 : recursiveTailChunk (recursiveAlphaBounds 761 1200) 160 24 8 = 62351682209 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 761 1200) 160 24 8 = 62351682209 := by
    decide +kernel
  exact (tailFast 24 8).trans checked

set_option maxRecDepth 10000 in
theorem tailRows1To32 : recursiveTailChunk (recursiveAlphaBounds 761 1200) 160 0 32 = 336023955527 := by
  have h16 : recursiveTailChunk (recursiveAlphaBounds 761 1200) 160 0 16 = 196761590631 :=
    tailJoin 0 8 8 105490286764 91271303867 tailChunk0 tailChunk8
  have h24 : recursiveTailChunk (recursiveAlphaBounds 761 1200) 160 0 24 = 273672273318 :=
    tailJoin 0 16 8 196761590631 76910682687 h16 tailChunk16
  have h32 : recursiveTailChunk (recursiveAlphaBounds 761 1200) 160 0 32 = 336023955527 :=
    tailJoin 0 24 8 273672273318 62351682209 h24 tailChunk24
  exact h32

end Landau.CertificateCell761Replay
