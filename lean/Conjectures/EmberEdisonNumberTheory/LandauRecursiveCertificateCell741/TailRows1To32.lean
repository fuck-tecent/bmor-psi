import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell741.Support

namespace Landau.CertificateCell741Replay

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk0 : recursiveTailChunk (recursiveAlphaBounds 741 1200) 160 0 8 = 103710546243 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 741 1200) 160 0 8 = 103710546243 := by
    decide +kernel
  exact (tailFast 0 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk8 : recursiveTailChunk (recursiveAlphaBounds 741 1200) 160 8 8 = 90380660289 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 741 1200) 160 8 8 = 90380660289 := by
    decide +kernel
  exact (tailFast 8 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk16 : recursiveTailChunk (recursiveAlphaBounds 741 1200) 160 16 8 = 76821738344 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 741 1200) 160 16 8 = 76821738344 := by
    decide +kernel
  exact (tailFast 16 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk24 : recursiveTailChunk (recursiveAlphaBounds 741 1200) 160 24 8 = 62950232103 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 741 1200) 160 24 8 = 62950232103 := by
    decide +kernel
  exact (tailFast 24 8).trans checked

set_option maxRecDepth 10000 in
theorem tailRows1To32 : recursiveTailChunk (recursiveAlphaBounds 741 1200) 160 0 32 = 333863176979 := by
  have h16 : recursiveTailChunk (recursiveAlphaBounds 741 1200) 160 0 16 = 194091206532 :=
    tailJoin 0 8 8 103710546243 90380660289 tailChunk0 tailChunk8
  have h24 : recursiveTailChunk (recursiveAlphaBounds 741 1200) 160 0 24 = 270912944876 :=
    tailJoin 0 16 8 194091206532 76821738344 h16 tailChunk16
  have h32 : recursiveTailChunk (recursiveAlphaBounds 741 1200) 160 0 32 = 333863176979 :=
    tailJoin 0 24 8 270912944876 62950232103 h24 tailChunk24
  exact h32

end Landau.CertificateCell741Replay
