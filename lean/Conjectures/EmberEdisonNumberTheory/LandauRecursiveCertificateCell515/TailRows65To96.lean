import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell515.Support

namespace Landau.CertificateCell515Replay

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk64 : recursiveTailChunk (recursiveAlphaBounds 515 1200) 160 64 8 = 16280778716 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 515 1200) 160 64 8 = 16280778716 := by
    decide +kernel
  exact (tailFast 64 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk72 : recursiveTailChunk (recursiveAlphaBounds 515 1200) 160 72 8 = 8500617409 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 515 1200) 160 72 8 = 8500617409 := by
    decide +kernel
  exact (tailFast 72 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk80 : recursiveTailChunk (recursiveAlphaBounds 515 1200) 160 80 8 = 1312582052 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 515 1200) 160 80 8 = 1312582052 := by
    decide +kernel
  exact (tailFast 80 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk88 : recursiveTailChunk (recursiveAlphaBounds 515 1200) 160 88 8 = 0 := by
  exact Landau.CertificateCell515Replay.ShortTailBound.recursiveTailChunk_eq_zero_of_check
    (recursiveAlphaBounds 515 1200) 160 88 8 (by decide +kernel)

set_option maxRecDepth 10000 in
theorem tailRows65To96 : recursiveTailChunk (recursiveAlphaBounds 515 1200) 160 64 32 = 26093978177 := by
  have h16 : recursiveTailChunk (recursiveAlphaBounds 515 1200) 160 64 16 = 24781396125 :=
    tailJoin 64 8 8 16280778716 8500617409 tailChunk64 tailChunk72
  have h24 : recursiveTailChunk (recursiveAlphaBounds 515 1200) 160 64 24 = 26093978177 :=
    tailJoin 64 16 8 24781396125 1312582052 h16 tailChunk80
  have h32 : recursiveTailChunk (recursiveAlphaBounds 515 1200) 160 64 32 = 26093978177 :=
    tailJoin 64 24 8 26093978177 0 h24 tailChunk88
  exact h32

end Landau.CertificateCell515Replay
