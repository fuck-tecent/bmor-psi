import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell518.Support

namespace Landau.CertificateCell518Replay

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk0 : recursiveTailChunk (recursiveAlphaBounds 518 1200) 160 0 8 = 75406704386 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 518 1200) 160 0 8 = 75406704386 := by
    decide +kernel
  exact (tailFast 0 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk8 : recursiveTailChunk (recursiveAlphaBounds 518 1200) 160 8 8 = 68009990720 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 518 1200) 160 8 8 = 68009990720 := by
    decide +kernel
  exact (tailFast 8 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk16 : recursiveTailChunk (recursiveAlphaBounds 518 1200) 160 16 8 = 60670552622 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 518 1200) 160 16 8 = 60670552622 := by
    decide +kernel
  exact (tailFast 16 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk24 : recursiveTailChunk (recursiveAlphaBounds 518 1200) 160 24 8 = 53522605492 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 518 1200) 160 24 8 = 53522605492 := by
    decide +kernel
  exact (tailFast 24 8).trans checked

set_option maxRecDepth 10000 in
theorem tailRows1To32 : recursiveTailChunk (recursiveAlphaBounds 518 1200) 160 0 32 = 257609853220 := by
  have h16 : recursiveTailChunk (recursiveAlphaBounds 518 1200) 160 0 16 = 143416695106 :=
    tailJoin 0 8 8 75406704386 68009990720 tailChunk0 tailChunk8
  have h24 : recursiveTailChunk (recursiveAlphaBounds 518 1200) 160 0 24 = 204087247728 :=
    tailJoin 0 16 8 143416695106 60670552622 h16 tailChunk16
  have h32 : recursiveTailChunk (recursiveAlphaBounds 518 1200) 160 0 32 = 257609853220 :=
    tailJoin 0 24 8 204087247728 53522605492 h24 tailChunk24
  exact h32

end Landau.CertificateCell518Replay
