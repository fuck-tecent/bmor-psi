import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell524.Support

namespace Landau.CertificateCell524Replay

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk32 : recursiveTailChunk (recursiveAlphaBounds 524 1200) 160 32 8 = 46269748250 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 524 1200) 160 32 8 = 46269748250 := by
    decide +kernel
  exact (tailFast 32 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk40 : recursiveTailChunk (recursiveAlphaBounds 524 1200) 160 40 8 = 38896234846 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 524 1200) 160 40 8 = 38896234846 := by
    decide +kernel
  exact (tailFast 40 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk48 : recursiveTailChunk (recursiveAlphaBounds 524 1200) 160 48 8 = 31262439039 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 524 1200) 160 48 8 = 31262439039 := by
    decide +kernel
  exact (tailFast 48 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk56 : recursiveTailChunk (recursiveAlphaBounds 524 1200) 160 56 8 = 23565927899 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 524 1200) 160 56 8 = 23565927899 := by
    decide +kernel
  exact (tailFast 56 8).trans checked

set_option maxRecDepth 10000 in
theorem tailRows33To64 : recursiveTailChunk (recursiveAlphaBounds 524 1200) 160 32 32 = 139994350034 := by
  have h16 : recursiveTailChunk (recursiveAlphaBounds 524 1200) 160 32 16 = 85165983096 :=
    tailJoin 32 8 8 46269748250 38896234846 tailChunk32 tailChunk40
  have h24 : recursiveTailChunk (recursiveAlphaBounds 524 1200) 160 32 24 = 116428422135 :=
    tailJoin 32 16 8 85165983096 31262439039 h16 tailChunk48
  have h32 : recursiveTailChunk (recursiveAlphaBounds 524 1200) 160 32 32 = 139994350034 :=
    tailJoin 32 24 8 116428422135 23565927899 h24 tailChunk56
  exact h32

end Landau.CertificateCell524Replay
