import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell742.Support

namespace Landau.CertificateCell742Replay

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk0 : recursiveTailChunk (recursiveAlphaBounds 742 1200) 160 0 8 = 103898653704 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 742 1200) 160 0 8 = 103898653704 := by
    decide +kernel
  exact (tailFast 0 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk8 : recursiveTailChunk (recursiveAlphaBounds 742 1200) 160 8 8 = 90409924887 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 742 1200) 160 8 8 = 90409924887 := by
    decide +kernel
  exact (tailFast 8 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk16 : recursiveTailChunk (recursiveAlphaBounds 742 1200) 160 16 8 = 76831440462 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 742 1200) 160 16 8 = 76831440462 := by
    decide +kernel
  exact (tailFast 16 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk24 : recursiveTailChunk (recursiveAlphaBounds 742 1200) 160 24 8 = 62852451963 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 742 1200) 160 24 8 = 62852451963 := by
    decide +kernel
  exact (tailFast 24 8).trans checked

set_option maxRecDepth 10000 in
theorem tailRows1To32 : recursiveTailChunk (recursiveAlphaBounds 742 1200) 160 0 32 = 333992471016 := by
  have h16 : recursiveTailChunk (recursiveAlphaBounds 742 1200) 160 0 16 = 194308578591 :=
    tailJoin 0 8 8 103898653704 90409924887 tailChunk0 tailChunk8
  have h24 : recursiveTailChunk (recursiveAlphaBounds 742 1200) 160 0 24 = 271140019053 :=
    tailJoin 0 16 8 194308578591 76831440462 h16 tailChunk16
  have h32 : recursiveTailChunk (recursiveAlphaBounds 742 1200) 160 0 32 = 333992471016 :=
    tailJoin 0 24 8 271140019053 62852451963 h24 tailChunk24
  exact h32

end Landau.CertificateCell742Replay
