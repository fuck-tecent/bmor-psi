import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell516.Support

namespace Landau.CertificateCell516Replay

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk64 : recursiveTailChunk (recursiveAlphaBounds 516 1200) 160 64 8 = 16251592176 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 516 1200) 160 64 8 = 16251592176 := by
    decide +kernel
  exact (tailFast 64 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk72 : recursiveTailChunk (recursiveAlphaBounds 516 1200) 160 72 8 = 8439520040 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 516 1200) 160 72 8 = 8439520040 := by
    decide +kernel
  exact (tailFast 72 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk80 : recursiveTailChunk (recursiveAlphaBounds 516 1200) 160 80 8 = 1199997126 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 516 1200) 160 80 8 = 1199997126 := by
    decide +kernel
  exact (tailFast 80 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk88 : recursiveTailChunk (recursiveAlphaBounds 516 1200) 160 88 8 = 0 := by
  exact Landau.CertificateCell516Replay.ShortTailBound.recursiveTailChunk_eq_zero_of_check
    (recursiveAlphaBounds 516 1200) 160 88 8 (by decide +kernel)

set_option maxRecDepth 10000 in
theorem tailRows65To96 : recursiveTailChunk (recursiveAlphaBounds 516 1200) 160 64 32 = 25891109342 := by
  have h16 : recursiveTailChunk (recursiveAlphaBounds 516 1200) 160 64 16 = 24691112216 :=
    tailJoin 64 8 8 16251592176 8439520040 tailChunk64 tailChunk72
  have h24 : recursiveTailChunk (recursiveAlphaBounds 516 1200) 160 64 24 = 25891109342 :=
    tailJoin 64 16 8 24691112216 1199997126 h16 tailChunk80
  have h32 : recursiveTailChunk (recursiveAlphaBounds 516 1200) 160 64 32 = 25891109342 :=
    tailJoin 64 24 8 25891109342 0 h24 tailChunk88
  exact h32

end Landau.CertificateCell516Replay
