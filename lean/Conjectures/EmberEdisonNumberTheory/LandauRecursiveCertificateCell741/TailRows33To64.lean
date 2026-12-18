import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell741.Support

namespace Landau.CertificateCell741Replay

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk32 : recursiveTailChunk (recursiveAlphaBounds 741 1200) 160 32 8 = 48540097204 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 741 1200) 160 32 8 = 48540097204 := by
    decide +kernel
  exact (tailFast 32 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk40 : recursiveTailChunk (recursiveAlphaBounds 741 1200) 160 40 8 = 34024510899 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 741 1200) 160 40 8 = 34024510899 := by
    decide +kernel
  exact (tailFast 40 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk48 : recursiveTailChunk (recursiveAlphaBounds 741 1200) 160 48 8 = 18922553615 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 741 1200) 160 48 8 = 18922553615 := by
    decide +kernel
  exact (tailFast 48 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk56 : recursiveTailChunk (recursiveAlphaBounds 741 1200) 160 56 8 = 4927367174 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 741 1200) 160 56 8 = 4927367174 := by
    decide +kernel
  exact (tailFast 56 8).trans checked

set_option maxRecDepth 10000 in
theorem tailRows33To64 : recursiveTailChunk (recursiveAlphaBounds 741 1200) 160 32 32 = 106414528892 := by
  have h16 : recursiveTailChunk (recursiveAlphaBounds 741 1200) 160 32 16 = 82564608103 :=
    tailJoin 32 8 8 48540097204 34024510899 tailChunk32 tailChunk40
  have h24 : recursiveTailChunk (recursiveAlphaBounds 741 1200) 160 32 24 = 101487161718 :=
    tailJoin 32 16 8 82564608103 18922553615 h16 tailChunk48
  have h32 : recursiveTailChunk (recursiveAlphaBounds 741 1200) 160 32 32 = 106414528892 :=
    tailJoin 32 24 8 101487161718 4927367174 h24 tailChunk56
  exact h32

end Landau.CertificateCell741Replay
