import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell527.Support

namespace Landau.CertificateCell527Replay

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk64 : recursiveTailChunk (recursiveAlphaBounds 527 1200) 160 64 8 = 15481965011 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 527 1200) 160 64 8 = 15481965011 := by
    decide +kernel
  exact (tailFast 64 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk72 : recursiveTailChunk (recursiveAlphaBounds 527 1200) 160 72 8 = 7310055772 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 527 1200) 160 72 8 = 7310055772 := by
    decide +kernel
  exact (tailFast 72 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk80 : recursiveTailChunk (recursiveAlphaBounds 527 1200) 160 80 8 = 580636209 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 527 1200) 160 80 8 = 580636209 := by
    decide +kernel
  exact (tailFast 80 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk88 : recursiveTailChunk (recursiveAlphaBounds 527 1200) 160 88 8 = 0 := by
  exact Landau.CertificateCell527Replay.ShortTailBound.recursiveTailChunk_eq_zero_of_check
    (recursiveAlphaBounds 527 1200) 160 88 8 (by decide +kernel)

set_option maxRecDepth 10000 in
theorem tailRows65To96 : recursiveTailChunk (recursiveAlphaBounds 527 1200) 160 64 32 = 23372656992 := by
  have h16 : recursiveTailChunk (recursiveAlphaBounds 527 1200) 160 64 16 = 22792020783 :=
    tailJoin 64 8 8 15481965011 7310055772 tailChunk64 tailChunk72
  have h24 : recursiveTailChunk (recursiveAlphaBounds 527 1200) 160 64 24 = 23372656992 :=
    tailJoin 64 16 8 22792020783 580636209 h16 tailChunk80
  have h32 : recursiveTailChunk (recursiveAlphaBounds 527 1200) 160 64 32 = 23372656992 :=
    tailJoin 64 24 8 23372656992 0 h24 tailChunk88
  exact h32

end Landau.CertificateCell527Replay
