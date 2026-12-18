import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell526.Support

namespace Landau.CertificateCell526Replay

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk0 : recursiveTailChunk (recursiveAlphaBounds 526 1200) 160 0 8 = 76855720608 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 526 1200) 160 0 8 = 76855720608 := by
    decide +kernel
  exact (tailFast 0 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk8 : recursiveTailChunk (recursiveAlphaBounds 526 1200) 160 8 8 = 69143904870 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 526 1200) 160 8 8 = 69143904870 := by
    decide +kernel
  exact (tailFast 8 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk16 : recursiveTailChunk (recursiveAlphaBounds 526 1200) 160 16 8 = 61656764079 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 526 1200) 160 16 8 = 61656764079 := by
    decide +kernel
  exact (tailFast 16 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk24 : recursiveTailChunk (recursiveAlphaBounds 526 1200) 160 24 8 = 53884515033 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 526 1200) 160 24 8 = 53884515033 := by
    decide +kernel
  exact (tailFast 24 8).trans checked

set_option maxRecDepth 10000 in
theorem tailRows1To32 : recursiveTailChunk (recursiveAlphaBounds 526 1200) 160 0 32 = 261540904590 := by
  have h16 : recursiveTailChunk (recursiveAlphaBounds 526 1200) 160 0 16 = 145999625478 :=
    tailJoin 0 8 8 76855720608 69143904870 tailChunk0 tailChunk8
  have h24 : recursiveTailChunk (recursiveAlphaBounds 526 1200) 160 0 24 = 207656389557 :=
    tailJoin 0 16 8 145999625478 61656764079 h16 tailChunk16
  have h32 : recursiveTailChunk (recursiveAlphaBounds 526 1200) 160 0 32 = 261540904590 :=
    tailJoin 0 24 8 207656389557 53884515033 h24 tailChunk24
  exact h32

end Landau.CertificateCell526Replay
