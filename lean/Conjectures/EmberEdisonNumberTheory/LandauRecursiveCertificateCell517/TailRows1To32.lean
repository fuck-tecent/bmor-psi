import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell517.Support

namespace Landau.CertificateCell517Replay

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk0 : recursiveTailChunk (recursiveAlphaBounds 517 1200) 160 0 8 = 75226419699 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 517 1200) 160 0 8 = 75226419699 := by
    decide +kernel
  exact (tailFast 0 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk8 : recursiveTailChunk (recursiveAlphaBounds 517 1200) 160 8 8 = 67854338246 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 517 1200) 160 8 8 = 67854338246 := by
    decide +kernel
  exact (tailFast 8 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk16 : recursiveTailChunk (recursiveAlphaBounds 517 1200) 160 16 8 = 60539962245 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 517 1200) 160 16 8 = 60539962245 := by
    decide +kernel
  exact (tailFast 16 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk24 : recursiveTailChunk (recursiveAlphaBounds 517 1200) 160 24 8 = 53416283721 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 517 1200) 160 24 8 = 53416283721 := by
    decide +kernel
  exact (tailFast 24 8).trans checked

set_option maxRecDepth 10000 in
theorem tailRows1To32 : recursiveTailChunk (recursiveAlphaBounds 517 1200) 160 0 32 = 257037003911 := by
  have h16 : recursiveTailChunk (recursiveAlphaBounds 517 1200) 160 0 16 = 143080757945 :=
    tailJoin 0 8 8 75226419699 67854338246 tailChunk0 tailChunk8
  have h24 : recursiveTailChunk (recursiveAlphaBounds 517 1200) 160 0 24 = 203620720190 :=
    tailJoin 0 16 8 143080757945 60539962245 h16 tailChunk16
  have h32 : recursiveTailChunk (recursiveAlphaBounds 517 1200) 160 0 32 = 257037003911 :=
    tailJoin 0 24 8 203620720190 53416283721 h24 tailChunk24
  exact h32

end Landau.CertificateCell517Replay
