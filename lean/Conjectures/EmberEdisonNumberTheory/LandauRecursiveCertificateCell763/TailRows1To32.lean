import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell763.Support

namespace Landau.CertificateCell763Replay

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk0 : recursiveTailChunk (recursiveAlphaBounds 763 1200) 160 0 8 = 105504207416 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 763 1200) 160 0 8 = 105504207416 := by
    decide +kernel
  exact (tailFast 0 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk8 : recursiveTailChunk (recursiveAlphaBounds 763 1200) 160 8 8 = 91250824106 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 763 1200) 160 8 8 = 91250824106 := by
    decide +kernel
  exact (tailFast 8 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk16 : recursiveTailChunk (recursiveAlphaBounds 763 1200) 160 16 8 = 76894610861 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 763 1200) 160 16 8 = 76894610861 := by
    decide +kernel
  exact (tailFast 16 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk24 : recursiveTailChunk (recursiveAlphaBounds 763 1200) 160 24 8 = 62268303021 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 763 1200) 160 24 8 = 62268303021 := by
    decide +kernel
  exact (tailFast 24 8).trans checked

set_option maxRecDepth 10000 in
theorem tailRows1To32 : recursiveTailChunk (recursiveAlphaBounds 763 1200) 160 0 32 = 335917945404 := by
  have h16 : recursiveTailChunk (recursiveAlphaBounds 763 1200) 160 0 16 = 196755031522 :=
    tailJoin 0 8 8 105504207416 91250824106 tailChunk0 tailChunk8
  have h24 : recursiveTailChunk (recursiveAlphaBounds 763 1200) 160 0 24 = 273649642383 :=
    tailJoin 0 16 8 196755031522 76894610861 h16 tailChunk16
  have h32 : recursiveTailChunk (recursiveAlphaBounds 763 1200) 160 0 32 = 335917945404 :=
    tailJoin 0 24 8 273649642383 62268303021 h24 tailChunk24
  exact h32

end Landau.CertificateCell763Replay
