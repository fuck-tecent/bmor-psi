import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell750.Support

namespace Landau.CertificateCell750Replay

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk0 : recursiveTailChunk (recursiveAlphaBounds 750 1200) 160 0 8 = 104600490220 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 750 1200) 160 0 8 = 104600490220 := by
    decide +kernel
  exact (tailFast 0 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk8 : recursiveTailChunk (recursiveAlphaBounds 750 1200) 160 8 8 = 90866207755 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 750 1200) 160 8 8 = 90866207755 := by
    decide +kernel
  exact (tailFast 8 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk16 : recursiveTailChunk (recursiveAlphaBounds 750 1200) 160 16 8 = 76940355631 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 750 1200) 160 16 8 = 76940355631 := by
    decide +kernel
  exact (tailFast 16 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk24 : recursiveTailChunk (recursiveAlphaBounds 750 1200) 160 24 8 = 62700161329 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 750 1200) 160 24 8 = 62700161329 := by
    decide +kernel
  exact (tailFast 24 8).trans checked

set_option maxRecDepth 10000 in
theorem tailRows1To32 : recursiveTailChunk (recursiveAlphaBounds 750 1200) 160 0 32 = 335107214935 := by
  have h16 : recursiveTailChunk (recursiveAlphaBounds 750 1200) 160 0 16 = 195466697975 :=
    tailJoin 0 8 8 104600490220 90866207755 tailChunk0 tailChunk8
  have h24 : recursiveTailChunk (recursiveAlphaBounds 750 1200) 160 0 24 = 272407053606 :=
    tailJoin 0 16 8 195466697975 76940355631 h16 tailChunk16
  have h32 : recursiveTailChunk (recursiveAlphaBounds 750 1200) 160 0 32 = 335107214935 :=
    tailJoin 0 24 8 272407053606 62700161329 h24 tailChunk24
  exact h32

end Landau.CertificateCell750Replay
