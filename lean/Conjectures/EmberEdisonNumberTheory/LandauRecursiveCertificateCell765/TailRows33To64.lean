import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell765.Support

namespace Landau.CertificateCell765Replay

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk32 : recursiveTailChunk (recursiveAlphaBounds 765 1200) 160 32 8 = 46853462038 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 765 1200) 160 32 8 = 46853462038 := by
    decide +kernel
  exact (tailFast 32 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk40 : recursiveTailChunk (recursiveAlphaBounds 765 1200) 160 40 8 = 31410068193 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 765 1200) 160 40 8 = 31410068193 := by
    decide +kernel
  exact (tailFast 40 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk48 : recursiveTailChunk (recursiveAlphaBounds 765 1200) 160 48 8 = 16195962761 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 765 1200) 160 48 8 = 16195962761 := by
    decide +kernel
  exact (tailFast 48 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk56 : recursiveTailChunk (recursiveAlphaBounds 765 1200) 160 56 8 = 2433355701 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 765 1200) 160 56 8 = 2433355701 := by
    decide +kernel
  exact (tailFast 56 8).trans checked

set_option maxRecDepth 10000 in
theorem tailRows33To64 : recursiveTailChunk (recursiveAlphaBounds 765 1200) 160 32 32 = 96892848693 := by
  have h16 : recursiveTailChunk (recursiveAlphaBounds 765 1200) 160 32 16 = 78263530231 :=
    tailJoin 32 8 8 46853462038 31410068193 tailChunk32 tailChunk40
  have h24 : recursiveTailChunk (recursiveAlphaBounds 765 1200) 160 32 24 = 94459492992 :=
    tailJoin 32 16 8 78263530231 16195962761 h16 tailChunk48
  have h32 : recursiveTailChunk (recursiveAlphaBounds 765 1200) 160 32 32 = 96892848693 :=
    tailJoin 32 24 8 94459492992 2433355701 h24 tailChunk56
  exact h32

end Landau.CertificateCell765Replay
