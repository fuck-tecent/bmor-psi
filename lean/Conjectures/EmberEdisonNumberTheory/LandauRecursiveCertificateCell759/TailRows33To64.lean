import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell759.Support

namespace Landau.CertificateCell759Replay

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk32 : recursiveTailChunk (recursiveAlphaBounds 759 1200) 160 32 8 = 47370648150 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 759 1200) 160 32 8 = 47370648150 := by
    decide +kernel
  exact (tailFast 32 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk40 : recursiveTailChunk (recursiveAlphaBounds 759 1200) 160 40 8 = 31917263449 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 759 1200) 160 40 8 = 31917263449 := by
    decide +kernel
  exact (tailFast 40 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk48 : recursiveTailChunk (recursiveAlphaBounds 759 1200) 160 48 8 = 16899947903 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 759 1200) 160 48 8 = 16899947903 := by
    decide +kernel
  exact (tailFast 48 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk56 : recursiveTailChunk (recursiveAlphaBounds 759 1200) 160 56 8 = 2908672787 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 759 1200) 160 56 8 = 2908672787 := by
    decide +kernel
  exact (tailFast 56 8).trans checked

set_option maxRecDepth 10000 in
theorem tailRows33To64 : recursiveTailChunk (recursiveAlphaBounds 759 1200) 160 32 32 = 99096532289 := by
  have h16 : recursiveTailChunk (recursiveAlphaBounds 759 1200) 160 32 16 = 79287911599 :=
    tailJoin 32 8 8 47370648150 31917263449 tailChunk32 tailChunk40
  have h24 : recursiveTailChunk (recursiveAlphaBounds 759 1200) 160 32 24 = 96187859502 :=
    tailJoin 32 16 8 79287911599 16899947903 h16 tailChunk48
  have h32 : recursiveTailChunk (recursiveAlphaBounds 759 1200) 160 32 32 = 99096532289 :=
    tailJoin 32 24 8 96187859502 2908672787 h24 tailChunk56
  exact h32

end Landau.CertificateCell759Replay
