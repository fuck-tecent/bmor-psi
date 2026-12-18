import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell517.Support

namespace Landau.CertificateCell517Replay

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk64 : recursiveTailChunk (recursiveAlphaBounds 517 1200) 160 64 8 = 16153455742 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 517 1200) 160 64 8 = 16153455742 := by
    decide +kernel
  exact (tailFast 64 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk72 : recursiveTailChunk (recursiveAlphaBounds 517 1200) 160 72 8 = 8308928587 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 517 1200) 160 72 8 = 8308928587 := by
    decide +kernel
  exact (tailFast 72 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk80 : recursiveTailChunk (recursiveAlphaBounds 517 1200) 160 80 8 = 1156490604 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 517 1200) 160 80 8 = 1156490604 := by
    decide +kernel
  exact (tailFast 80 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk88 : recursiveTailChunk (recursiveAlphaBounds 517 1200) 160 88 8 = 0 := by
  exact Landau.CertificateCell517Replay.ShortTailBound.recursiveTailChunk_eq_zero_of_check
    (recursiveAlphaBounds 517 1200) 160 88 8 (by decide +kernel)

set_option maxRecDepth 10000 in
theorem tailRows65To96 : recursiveTailChunk (recursiveAlphaBounds 517 1200) 160 64 32 = 25618874933 := by
  have h16 : recursiveTailChunk (recursiveAlphaBounds 517 1200) 160 64 16 = 24462384329 :=
    tailJoin 64 8 8 16153455742 8308928587 tailChunk64 tailChunk72
  have h24 : recursiveTailChunk (recursiveAlphaBounds 517 1200) 160 64 24 = 25618874933 :=
    tailJoin 64 16 8 24462384329 1156490604 h16 tailChunk80
  have h32 : recursiveTailChunk (recursiveAlphaBounds 517 1200) 160 64 32 = 25618874933 :=
    tailJoin 64 24 8 25618874933 0 h24 tailChunk88
  exact h32

end Landau.CertificateCell517Replay
