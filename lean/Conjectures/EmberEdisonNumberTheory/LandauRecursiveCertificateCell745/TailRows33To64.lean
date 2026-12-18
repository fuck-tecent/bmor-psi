import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell745.Support

namespace Landau.CertificateCell745Replay

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk32 : recursiveTailChunk (recursiveAlphaBounds 745 1200) 160 32 8 = 48266954662 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 745 1200) 160 32 8 = 48266954662 := by
    decide +kernel
  exact (tailFast 32 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk40 : recursiveTailChunk (recursiveAlphaBounds 745 1200) 160 40 8 = 33435170756 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 745 1200) 160 40 8 = 33435170756 := by
    decide +kernel
  exact (tailFast 40 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk48 : recursiveTailChunk (recursiveAlphaBounds 745 1200) 160 48 8 = 18344223277 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 745 1200) 160 48 8 = 18344223277 := by
    decide +kernel
  exact (tailFast 48 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk56 : recursiveTailChunk (recursiveAlphaBounds 745 1200) 160 56 8 = 4393184558 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 745 1200) 160 56 8 = 4393184558 := by
    decide +kernel
  exact (tailFast 56 8).trans checked

set_option maxRecDepth 10000 in
theorem tailRows33To64 : recursiveTailChunk (recursiveAlphaBounds 745 1200) 160 32 32 = 104439533253 := by
  have h16 : recursiveTailChunk (recursiveAlphaBounds 745 1200) 160 32 16 = 81702125418 :=
    tailJoin 32 8 8 48266954662 33435170756 tailChunk32 tailChunk40
  have h24 : recursiveTailChunk (recursiveAlphaBounds 745 1200) 160 32 24 = 100046348695 :=
    tailJoin 32 16 8 81702125418 18344223277 h16 tailChunk48
  have h32 : recursiveTailChunk (recursiveAlphaBounds 745 1200) 160 32 32 = 104439533253 :=
    tailJoin 32 24 8 100046348695 4393184558 h24 tailChunk56
  exact h32

end Landau.CertificateCell745Replay
