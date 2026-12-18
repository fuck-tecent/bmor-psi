import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell748.Support

namespace Landau.CertificateCell748Replay

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk32 : recursiveTailChunk (recursiveAlphaBounds 748 1200) 160 32 8 = 48246839342 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 748 1200) 160 32 8 = 48246839342 := by
    decide +kernel
  exact (tailFast 32 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk40 : recursiveTailChunk (recursiveAlphaBounds 748 1200) 160 40 8 = 33127129304 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 748 1200) 160 40 8 = 33127129304 := by
    decide +kernel
  exact (tailFast 40 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk48 : recursiveTailChunk (recursiveAlphaBounds 748 1200) 160 48 8 = 18070378109 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 748 1200) 160 48 8 = 18070378109 := by
    decide +kernel
  exact (tailFast 48 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk56 : recursiveTailChunk (recursiveAlphaBounds 748 1200) 160 56 8 = 3966873850 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 748 1200) 160 56 8 = 3966873850 := by
    decide +kernel
  exact (tailFast 56 8).trans checked

set_option maxRecDepth 10000 in
theorem tailRows33To64 : recursiveTailChunk (recursiveAlphaBounds 748 1200) 160 32 32 = 103411220605 := by
  have h16 : recursiveTailChunk (recursiveAlphaBounds 748 1200) 160 32 16 = 81373968646 :=
    tailJoin 32 8 8 48246839342 33127129304 tailChunk32 tailChunk40
  have h24 : recursiveTailChunk (recursiveAlphaBounds 748 1200) 160 32 24 = 99444346755 :=
    tailJoin 32 16 8 81373968646 18070378109 h16 tailChunk48
  have h32 : recursiveTailChunk (recursiveAlphaBounds 748 1200) 160 32 32 = 103411220605 :=
    tailJoin 32 24 8 99444346755 3966873850 h24 tailChunk56
  exact h32

end Landau.CertificateCell748Replay
