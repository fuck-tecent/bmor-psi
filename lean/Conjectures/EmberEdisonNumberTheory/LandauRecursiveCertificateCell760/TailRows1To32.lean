import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell760.Support

namespace Landau.CertificateCell760Replay

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk0 : recursiveTailChunk (recursiveAlphaBounds 760 1200) 160 0 8 = 105329952560 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 760 1200) 160 0 8 = 105329952560 := by
    decide +kernel
  exact (tailFast 0 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk8 : recursiveTailChunk (recursiveAlphaBounds 760 1200) 160 8 8 = 91152089406 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 760 1200) 160 8 8 = 91152089406 := by
    decide +kernel
  exact (tailFast 8 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk16 : recursiveTailChunk (recursiveAlphaBounds 760 1200) 160 16 8 = 76889456410 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 760 1200) 160 16 8 = 76889456410 := by
    decide +kernel
  exact (tailFast 16 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk24 : recursiveTailChunk (recursiveAlphaBounds 760 1200) 160 24 8 = 62441568061 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 760 1200) 160 24 8 = 62441568061 := by
    decide +kernel
  exact (tailFast 24 8).trans checked

set_option maxRecDepth 10000 in
theorem tailRows1To32 : recursiveTailChunk (recursiveAlphaBounds 760 1200) 160 0 32 = 335813066437 := by
  have h16 : recursiveTailChunk (recursiveAlphaBounds 760 1200) 160 0 16 = 196482041966 :=
    tailJoin 0 8 8 105329952560 91152089406 tailChunk0 tailChunk8
  have h24 : recursiveTailChunk (recursiveAlphaBounds 760 1200) 160 0 24 = 273371498376 :=
    tailJoin 0 16 8 196482041966 76889456410 h16 tailChunk16
  have h32 : recursiveTailChunk (recursiveAlphaBounds 760 1200) 160 0 32 = 335813066437 :=
    tailJoin 0 24 8 273371498376 62441568061 h24 tailChunk24
  exact h32

end Landau.CertificateCell760Replay
