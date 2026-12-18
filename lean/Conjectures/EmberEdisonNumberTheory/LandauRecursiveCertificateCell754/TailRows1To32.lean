import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell754.Support

namespace Landau.CertificateCell754Replay

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk0 : recursiveTailChunk (recursiveAlphaBounds 754 1200) 160 0 8 = 104958870433 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 754 1200) 160 0 8 = 104958870433 := by
    decide +kernel
  exact (tailFast 0 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk8 : recursiveTailChunk (recursiveAlphaBounds 754 1200) 160 8 8 = 90994356029 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 754 1200) 160 8 8 = 90994356029 := by
    decide +kernel
  exact (tailFast 8 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk16 : recursiveTailChunk (recursiveAlphaBounds 754 1200) 160 16 8 = 76928826078 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 754 1200) 160 16 8 = 76928826078 := by
    decide +kernel
  exact (tailFast 16 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk24 : recursiveTailChunk (recursiveAlphaBounds 754 1200) 160 24 8 = 62554638951 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 754 1200) 160 24 8 = 62554638951 := by
    decide +kernel
  exact (tailFast 24 8).trans checked

set_option maxRecDepth 10000 in
theorem tailRows1To32 : recursiveTailChunk (recursiveAlphaBounds 754 1200) 160 0 32 = 335436691491 := by
  have h16 : recursiveTailChunk (recursiveAlphaBounds 754 1200) 160 0 16 = 195953226462 :=
    tailJoin 0 8 8 104958870433 90994356029 tailChunk0 tailChunk8
  have h24 : recursiveTailChunk (recursiveAlphaBounds 754 1200) 160 0 24 = 272882052540 :=
    tailJoin 0 16 8 195953226462 76928826078 h16 tailChunk16
  have h32 : recursiveTailChunk (recursiveAlphaBounds 754 1200) 160 0 32 = 335436691491 :=
    tailJoin 0 24 8 272882052540 62554638951 h24 tailChunk24
  exact h32

end Landau.CertificateCell754Replay
