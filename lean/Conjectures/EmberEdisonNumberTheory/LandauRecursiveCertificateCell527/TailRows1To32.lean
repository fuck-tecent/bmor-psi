import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell527.Support

namespace Landau.CertificateCell527Replay

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk0 : recursiveTailChunk (recursiveAlphaBounds 527 1200) 160 0 8 = 76984025950 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 527 1200) 160 0 8 = 76984025950 := by
    decide +kernel
  exact (tailFast 0 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk8 : recursiveTailChunk (recursiveAlphaBounds 527 1200) 160 8 8 = 69300358593 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 527 1200) 160 8 8 = 69300358593 := by
    decide +kernel
  exact (tailFast 8 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk16 : recursiveTailChunk (recursiveAlphaBounds 527 1200) 160 16 8 = 61787267496 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 527 1200) 160 16 8 = 61787267496 := by
    decide +kernel
  exact (tailFast 16 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk24 : recursiveTailChunk (recursiveAlphaBounds 527 1200) 160 24 8 = 53989193184 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 527 1200) 160 24 8 = 53989193184 := by
    decide +kernel
  exact (tailFast 24 8).trans checked

set_option maxRecDepth 10000 in
theorem tailRows1To32 : recursiveTailChunk (recursiveAlphaBounds 527 1200) 160 0 32 = 262060845223 := by
  have h16 : recursiveTailChunk (recursiveAlphaBounds 527 1200) 160 0 16 = 146284384543 :=
    tailJoin 0 8 8 76984025950 69300358593 tailChunk0 tailChunk8
  have h24 : recursiveTailChunk (recursiveAlphaBounds 527 1200) 160 0 24 = 208071652039 :=
    tailJoin 0 16 8 146284384543 61787267496 h16 tailChunk16
  have h32 : recursiveTailChunk (recursiveAlphaBounds 527 1200) 160 0 32 = 262060845223 :=
    tailJoin 0 24 8 208071652039 53989193184 h24 tailChunk24
  exact h32

end Landau.CertificateCell527Replay
