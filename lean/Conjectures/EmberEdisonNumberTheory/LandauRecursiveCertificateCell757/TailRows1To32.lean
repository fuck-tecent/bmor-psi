import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell757.Support

namespace Landau.CertificateCell757Replay

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk0 : recursiveTailChunk (recursiveAlphaBounds 757 1200) 160 0 8 = 105183554763 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 757 1200) 160 0 8 = 105183554763 := by
    decide +kernel
  exact (tailFast 0 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk8 : recursiveTailChunk (recursiveAlphaBounds 757 1200) 160 8 8 = 91079122882 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 757 1200) 160 8 8 = 91079122882 := by
    decide +kernel
  exact (tailFast 8 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk16 : recursiveTailChunk (recursiveAlphaBounds 757 1200) 160 16 8 = 76980841962 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 757 1200) 160 16 8 = 76980841962 := by
    decide +kernel
  exact (tailFast 16 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk24 : recursiveTailChunk (recursiveAlphaBounds 757 1200) 160 24 8 = 62504091285 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 757 1200) 160 24 8 = 62504091285 := by
    decide +kernel
  exact (tailFast 24 8).trans checked

set_option maxRecDepth 10000 in
theorem tailRows1To32 : recursiveTailChunk (recursiveAlphaBounds 757 1200) 160 0 32 = 335747610892 := by
  have h16 : recursiveTailChunk (recursiveAlphaBounds 757 1200) 160 0 16 = 196262677645 :=
    tailJoin 0 8 8 105183554763 91079122882 tailChunk0 tailChunk8
  have h24 : recursiveTailChunk (recursiveAlphaBounds 757 1200) 160 0 24 = 273243519607 :=
    tailJoin 0 16 8 196262677645 76980841962 h16 tailChunk16
  have h32 : recursiveTailChunk (recursiveAlphaBounds 757 1200) 160 0 32 = 335747610892 :=
    tailJoin 0 24 8 273243519607 62504091285 h24 tailChunk24
  exact h32

end Landau.CertificateCell757Replay
