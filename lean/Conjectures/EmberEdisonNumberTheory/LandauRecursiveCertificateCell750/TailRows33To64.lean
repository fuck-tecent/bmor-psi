import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell750.Support

namespace Landau.CertificateCell750Replay

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk32 : recursiveTailChunk (recursiveAlphaBounds 750 1200) 160 32 8 = 48047454735 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 750 1200) 160 32 8 = 48047454735 := by
    decide +kernel
  exact (tailFast 32 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk40 : recursiveTailChunk (recursiveAlphaBounds 750 1200) 160 40 8 = 32880729866 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 750 1200) 160 40 8 = 32880729866 := by
    decide +kernel
  exact (tailFast 40 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk48 : recursiveTailChunk (recursiveAlphaBounds 750 1200) 160 48 8 = 17837066232 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 750 1200) 160 48 8 = 17837066232 := by
    decide +kernel
  exact (tailFast 48 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk56 : recursiveTailChunk (recursiveAlphaBounds 750 1200) 160 56 8 = 3711489350 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 750 1200) 160 56 8 = 3711489350 := by
    decide +kernel
  exact (tailFast 56 8).trans checked

set_option maxRecDepth 10000 in
theorem tailRows33To64 : recursiveTailChunk (recursiveAlphaBounds 750 1200) 160 32 32 = 102476740183 := by
  have h16 : recursiveTailChunk (recursiveAlphaBounds 750 1200) 160 32 16 = 80928184601 :=
    tailJoin 32 8 8 48047454735 32880729866 tailChunk32 tailChunk40
  have h24 : recursiveTailChunk (recursiveAlphaBounds 750 1200) 160 32 24 = 98765250833 :=
    tailJoin 32 16 8 80928184601 17837066232 h16 tailChunk48
  have h32 : recursiveTailChunk (recursiveAlphaBounds 750 1200) 160 32 32 = 102476740183 :=
    tailJoin 32 24 8 98765250833 3711489350 h24 tailChunk56
  exact h32

end Landau.CertificateCell750Replay
