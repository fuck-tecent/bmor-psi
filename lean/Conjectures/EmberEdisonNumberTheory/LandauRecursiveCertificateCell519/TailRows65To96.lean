import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell519.Support

namespace Landau.CertificateCell519Replay

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk64 : recursiveTailChunk (recursiveAlphaBounds 519 1200) 160 64 8 = 16022976635 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 519 1200) 160 64 8 = 16022976635 := by
    decide +kernel
  exact (tailFast 64 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk72 : recursiveTailChunk (recursiveAlphaBounds 519 1200) 160 72 8 = 8114071858 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 519 1200) 160 72 8 = 8114071858 := by
    decide +kernel
  exact (tailFast 72 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk80 : recursiveTailChunk (recursiveAlphaBounds 519 1200) 160 80 8 = 998479695 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 519 1200) 160 80 8 = 998479695 := by
    decide +kernel
  exact (tailFast 80 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk88 : recursiveTailChunk (recursiveAlphaBounds 519 1200) 160 88 8 = 0 := by
  exact Landau.CertificateCell519Replay.ShortTailBound.recursiveTailChunk_eq_zero_of_check
    (recursiveAlphaBounds 519 1200) 160 88 8 (by decide +kernel)

set_option maxRecDepth 10000 in
theorem tailRows65To96 : recursiveTailChunk (recursiveAlphaBounds 519 1200) 160 64 32 = 25135528188 := by
  have h16 : recursiveTailChunk (recursiveAlphaBounds 519 1200) 160 64 16 = 24137048493 :=
    tailJoin 64 8 8 16022976635 8114071858 tailChunk64 tailChunk72
  have h24 : recursiveTailChunk (recursiveAlphaBounds 519 1200) 160 64 24 = 25135528188 :=
    tailJoin 64 16 8 24137048493 998479695 h16 tailChunk80
  have h32 : recursiveTailChunk (recursiveAlphaBounds 519 1200) 160 64 32 = 25135528188 :=
    tailJoin 64 24 8 25135528188 0 h24 tailChunk88
  exact h32

end Landau.CertificateCell519Replay
