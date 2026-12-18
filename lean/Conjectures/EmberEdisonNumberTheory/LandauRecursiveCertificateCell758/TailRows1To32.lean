import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell758.Support

namespace Landau.CertificateCell758Replay

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk0 : recursiveTailChunk (recursiveAlphaBounds 758 1200) 160 0 8 = 105240064948 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 758 1200) 160 0 8 = 105240064948 := by
    decide +kernel
  exact (tailFast 0 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk8 : recursiveTailChunk (recursiveAlphaBounds 758 1200) 160 8 8 = 91165185436 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 758 1200) 160 8 8 = 91165185436 := by
    decide +kernel
  exact (tailFast 8 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk16 : recursiveTailChunk (recursiveAlphaBounds 758 1200) 160 16 8 = 76977761899 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 758 1200) 160 16 8 = 76977761899 := by
    decide +kernel
  exact (tailFast 16 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk24 : recursiveTailChunk (recursiveAlphaBounds 758 1200) 160 24 8 = 62496354803 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 758 1200) 160 24 8 = 62496354803 := by
    decide +kernel
  exact (tailFast 24 8).trans checked

set_option maxRecDepth 10000 in
theorem tailRows1To32 : recursiveTailChunk (recursiveAlphaBounds 758 1200) 160 0 32 = 335879367086 := by
  have h16 : recursiveTailChunk (recursiveAlphaBounds 758 1200) 160 0 16 = 196405250384 :=
    tailJoin 0 8 8 105240064948 91165185436 tailChunk0 tailChunk8
  have h24 : recursiveTailChunk (recursiveAlphaBounds 758 1200) 160 0 24 = 273383012283 :=
    tailJoin 0 16 8 196405250384 76977761899 h16 tailChunk16
  have h32 : recursiveTailChunk (recursiveAlphaBounds 758 1200) 160 0 32 = 335879367086 :=
    tailJoin 0 24 8 273383012283 62496354803 h24 tailChunk24
  exact h32

end Landau.CertificateCell758Replay
