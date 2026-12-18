import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell526.Support

namespace Landau.CertificateCell526Replay

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk64 : recursiveTailChunk (recursiveAlphaBounds 526 1200) 160 64 8 = 15516622194 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 526 1200) 160 64 8 = 15516622194 := by
    decide +kernel
  exact (tailFast 64 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk72 : recursiveTailChunk (recursiveAlphaBounds 526 1200) 160 72 8 = 7377486633 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 526 1200) 160 72 8 = 7377486633 := by
    decide +kernel
  exact (tailFast 72 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk80 : recursiveTailChunk (recursiveAlphaBounds 526 1200) 160 80 8 = 614663431 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 526 1200) 160 80 8 = 614663431 := by
    decide +kernel
  exact (tailFast 80 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk88 : recursiveTailChunk (recursiveAlphaBounds 526 1200) 160 88 8 = 0 := by
  exact Landau.CertificateCell526Replay.ShortTailBound.recursiveTailChunk_eq_zero_of_check
    (recursiveAlphaBounds 526 1200) 160 88 8 (by decide +kernel)

set_option maxRecDepth 10000 in
theorem tailRows65To96 : recursiveTailChunk (recursiveAlphaBounds 526 1200) 160 64 32 = 23508772258 := by
  have h16 : recursiveTailChunk (recursiveAlphaBounds 526 1200) 160 64 16 = 22894108827 :=
    tailJoin 64 8 8 15516622194 7377486633 tailChunk64 tailChunk72
  have h24 : recursiveTailChunk (recursiveAlphaBounds 526 1200) 160 64 24 = 23508772258 :=
    tailJoin 64 16 8 22894108827 614663431 h16 tailChunk80
  have h32 : recursiveTailChunk (recursiveAlphaBounds 526 1200) 160 64 32 = 23508772258 :=
    tailJoin 64 24 8 23508772258 0 h24 tailChunk88
  exact h32

end Landau.CertificateCell526Replay
