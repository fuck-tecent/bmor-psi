import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell767.Support

namespace Landau.CertificateCell767Replay

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk0 : recursiveTailChunk (recursiveAlphaBounds 767 1200) 160 0 8 = 105831609428 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 767 1200) 160 0 8 = 105831609428 := by
    decide +kernel
  exact (tailFast 0 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk8 : recursiveTailChunk (recursiveAlphaBounds 767 1200) 160 8 8 = 91297826453 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 767 1200) 160 8 8 = 91297826453 := by
    decide +kernel
  exact (tailFast 8 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk16 : recursiveTailChunk (recursiveAlphaBounds 767 1200) 160 16 8 = 76862027603 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 767 1200) 160 16 8 = 76862027603 := by
    decide +kernel
  exact (tailFast 16 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk24 : recursiveTailChunk (recursiveAlphaBounds 767 1200) 160 24 8 = 62101417531 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 767 1200) 160 24 8 = 62101417531 := by
    decide +kernel
  exact (tailFast 24 8).trans checked

set_option maxRecDepth 10000 in
theorem tailRows1To32 : recursiveTailChunk (recursiveAlphaBounds 767 1200) 160 0 32 = 336092881015 := by
  have h16 : recursiveTailChunk (recursiveAlphaBounds 767 1200) 160 0 16 = 197129435881 :=
    tailJoin 0 8 8 105831609428 91297826453 tailChunk0 tailChunk8
  have h24 : recursiveTailChunk (recursiveAlphaBounds 767 1200) 160 0 24 = 273991463484 :=
    tailJoin 0 16 8 197129435881 76862027603 h16 tailChunk16
  have h32 : recursiveTailChunk (recursiveAlphaBounds 767 1200) 160 0 32 = 336092881015 :=
    tailJoin 0 24 8 273991463484 62101417531 h24 tailChunk24
  exact h32

end Landau.CertificateCell767Replay
