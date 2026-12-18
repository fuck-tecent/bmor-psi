import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell518.Support

namespace Landau.CertificateCell518Replay

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk64 : recursiveTailChunk (recursiveAlphaBounds 518 1200) 160 64 8 = 16053942507 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 518 1200) 160 64 8 = 16053942507 := by
    decide +kernel
  exact (tailFast 64 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk72 : recursiveTailChunk (recursiveAlphaBounds 518 1200) 160 72 8 = 8177088616 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 518 1200) 160 72 8 = 8177088616 := by
    decide +kernel
  exact (tailFast 72 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk80 : recursiveTailChunk (recursiveAlphaBounds 518 1200) 160 80 8 = 1112755653 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 518 1200) 160 80 8 = 1112755653 := by
    decide +kernel
  exact (tailFast 80 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk88 : recursiveTailChunk (recursiveAlphaBounds 518 1200) 160 88 8 = 0 := by
  exact Landau.CertificateCell518Replay.ShortTailBound.recursiveTailChunk_eq_zero_of_check
    (recursiveAlphaBounds 518 1200) 160 88 8 (by decide +kernel)

set_option maxRecDepth 10000 in
theorem tailRows65To96 : recursiveTailChunk (recursiveAlphaBounds 518 1200) 160 64 32 = 25343786776 := by
  have h16 : recursiveTailChunk (recursiveAlphaBounds 518 1200) 160 64 16 = 24231031123 :=
    tailJoin 64 8 8 16053942507 8177088616 tailChunk64 tailChunk72
  have h24 : recursiveTailChunk (recursiveAlphaBounds 518 1200) 160 64 24 = 25343786776 :=
    tailJoin 64 16 8 24231031123 1112755653 h16 tailChunk80
  have h32 : recursiveTailChunk (recursiveAlphaBounds 518 1200) 160 64 32 = 25343786776 :=
    tailJoin 64 24 8 25343786776 0 h24 tailChunk88
  exact h32

end Landau.CertificateCell518Replay
