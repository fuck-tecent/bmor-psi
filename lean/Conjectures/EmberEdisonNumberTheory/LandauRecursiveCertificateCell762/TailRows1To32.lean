import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell762.Support

namespace Landau.CertificateCell762Replay

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk0 : recursiveTailChunk (recursiveAlphaBounds 762 1200) 160 0 8 = 105549475822 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 762 1200) 160 0 8 = 105549475822 := by
    decide +kernel
  exact (tailFast 0 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk8 : recursiveTailChunk (recursiveAlphaBounds 762 1200) 160 8 8 = 91356090164 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 762 1200) 160 8 8 = 91356090164 := by
    decide +kernel
  exact (tailFast 8 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk16 : recursiveTailChunk (recursiveAlphaBounds 762 1200) 160 16 8 = 76903782238 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 762 1200) 160 16 8 = 76903782238 := by
    decide +kernel
  exact (tailFast 16 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk24 : recursiveTailChunk (recursiveAlphaBounds 762 1200) 160 24 8 = 62334836285 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 762 1200) 160 24 8 = 62334836285 := by
    decide +kernel
  exact (tailFast 24 8).trans checked

set_option maxRecDepth 10000 in
theorem tailRows1To32 : recursiveTailChunk (recursiveAlphaBounds 762 1200) 160 0 32 = 336144184509 := by
  have h16 : recursiveTailChunk (recursiveAlphaBounds 762 1200) 160 0 16 = 196905565986 :=
    tailJoin 0 8 8 105549475822 91356090164 tailChunk0 tailChunk8
  have h24 : recursiveTailChunk (recursiveAlphaBounds 762 1200) 160 0 24 = 273809348224 :=
    tailJoin 0 16 8 196905565986 76903782238 h16 tailChunk16
  have h32 : recursiveTailChunk (recursiveAlphaBounds 762 1200) 160 0 32 = 336144184509 :=
    tailJoin 0 24 8 273809348224 62334836285 h24 tailChunk24
  exact h32

end Landau.CertificateCell762Replay
