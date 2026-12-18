import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell525.Support

namespace Landau.CertificateCell525Replay

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk64 : recursiveTailChunk (recursiveAlphaBounds 525 1200) 160 64 8 = 15620748610 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 525 1200) 160 64 8 = 15620748610 := by
    decide +kernel
  exact (tailFast 64 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk72 : recursiveTailChunk (recursiveAlphaBounds 525 1200) 160 72 8 = 7444086580 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 525 1200) 160 72 8 = 7444086580 := by
    decide +kernel
  exact (tailFast 72 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk80 : recursiveTailChunk (recursiveAlphaBounds 525 1200) 160 80 8 = 648538167 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 525 1200) 160 80 8 = 648538167 := by
    decide +kernel
  exact (tailFast 80 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk88 : recursiveTailChunk (recursiveAlphaBounds 525 1200) 160 88 8 = 0 := by
  exact Landau.CertificateCell525Replay.ShortTailBound.recursiveTailChunk_eq_zero_of_check
    (recursiveAlphaBounds 525 1200) 160 88 8 (by decide +kernel)

set_option maxRecDepth 10000 in
theorem tailRows65To96 : recursiveTailChunk (recursiveAlphaBounds 525 1200) 160 64 32 = 23713373357 := by
  have h16 : recursiveTailChunk (recursiveAlphaBounds 525 1200) 160 64 16 = 23064835190 :=
    tailJoin 64 8 8 15620748610 7444086580 tailChunk64 tailChunk72
  have h24 : recursiveTailChunk (recursiveAlphaBounds 525 1200) 160 64 24 = 23713373357 :=
    tailJoin 64 16 8 23064835190 648538167 h16 tailChunk80
  have h32 : recursiveTailChunk (recursiveAlphaBounds 525 1200) 160 64 32 = 23713373357 :=
    tailJoin 64 24 8 23713373357 0 h24 tailChunk88
  exact h32

end Landau.CertificateCell525Replay
