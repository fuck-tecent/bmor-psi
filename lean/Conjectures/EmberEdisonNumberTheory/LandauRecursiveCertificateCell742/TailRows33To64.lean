import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell742.Support

namespace Landau.CertificateCell742Replay

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk32 : recursiveTailChunk (recursiveAlphaBounds 742 1200) 160 32 8 = 48509556139 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 742 1200) 160 32 8 = 48509556139 := by
    decide +kernel
  exact (tailFast 32 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk40 : recursiveTailChunk (recursiveAlphaBounds 742 1200) 160 40 8 = 33885841357 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 742 1200) 160 40 8 = 33885841357 := by
    decide +kernel
  exact (tailFast 40 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk48 : recursiveTailChunk (recursiveAlphaBounds 742 1200) 160 48 8 = 18737794347 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 742 1200) 160 48 8 = 18737794347 := by
    decide +kernel
  exact (tailFast 48 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk56 : recursiveTailChunk (recursiveAlphaBounds 742 1200) 160 56 8 = 4828264377 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 742 1200) 160 56 8 = 4828264377 := by
    decide +kernel
  exact (tailFast 56 8).trans checked

set_option maxRecDepth 10000 in
theorem tailRows33To64 : recursiveTailChunk (recursiveAlphaBounds 742 1200) 160 32 32 = 105961456220 := by
  have h16 : recursiveTailChunk (recursiveAlphaBounds 742 1200) 160 32 16 = 82395397496 :=
    tailJoin 32 8 8 48509556139 33885841357 tailChunk32 tailChunk40
  have h24 : recursiveTailChunk (recursiveAlphaBounds 742 1200) 160 32 24 = 101133191843 :=
    tailJoin 32 16 8 82395397496 18737794347 h16 tailChunk48
  have h32 : recursiveTailChunk (recursiveAlphaBounds 742 1200) 160 32 32 = 105961456220 :=
    tailJoin 32 24 8 101133191843 4828264377 h24 tailChunk56
  exact h32

end Landau.CertificateCell742Replay
