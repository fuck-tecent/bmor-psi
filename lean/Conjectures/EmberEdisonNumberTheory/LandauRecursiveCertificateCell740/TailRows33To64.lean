import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell740.Support

namespace Landau.CertificateCell740Replay

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk32 : recursiveTailChunk (recursiveAlphaBounds 740 1200) 160 32 8 = 48590647420 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 740 1200) 160 32 8 = 48590647420 := by
    decide +kernel
  exact (tailFast 32 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk40 : recursiveTailChunk (recursiveAlphaBounds 740 1200) 160 40 8 = 34125506469 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 740 1200) 160 40 8 = 34125506469 := by
    decide +kernel
  exact (tailFast 40 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk48 : recursiveTailChunk (recursiveAlphaBounds 740 1200) 160 48 8 = 19480807259 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 740 1200) 160 48 8 = 19480807259 := by
    decide +kernel
  exact (tailFast 48 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk56 : recursiveTailChunk (recursiveAlphaBounds 740 1200) 160 56 8 = 5041142733 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 740 1200) 160 56 8 = 5041142733 := by
    decide +kernel
  exact (tailFast 56 8).trans checked

set_option maxRecDepth 10000 in
theorem tailRows33To64 : recursiveTailChunk (recursiveAlphaBounds 740 1200) 160 32 32 = 107238103881 := by
  have h16 : recursiveTailChunk (recursiveAlphaBounds 740 1200) 160 32 16 = 82716153889 :=
    tailJoin 32 8 8 48590647420 34125506469 tailChunk32 tailChunk40
  have h24 : recursiveTailChunk (recursiveAlphaBounds 740 1200) 160 32 24 = 102196961148 :=
    tailJoin 32 16 8 82716153889 19480807259 h16 tailChunk48
  have h32 : recursiveTailChunk (recursiveAlphaBounds 740 1200) 160 32 32 = 107238103881 :=
    tailJoin 32 24 8 102196961148 5041142733 h24 tailChunk56
  exact h32

end Landau.CertificateCell740Replay
